module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AffineTerminal
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarData.Rows4

/-! Scalar interval contradictions and affine envelope certificates. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def affinermmmmmmppmpmpm : AffineTerminal where
  factors := [.relation (.fan (0,1,7) 6) false,
    .relation (.fan (0,2,8) 5) true,
    .relation (.fan (0,3,8) 6) true,
    .relation (.fan (0,5,8) 6) true,
    .relation (.fan (0,7,8) 6) true,
    .relation (.fan (1,2,7) 6) true,
    .relation (.fan (1,2,8) 6) true,
    .relation (.fan (2,3,6) 5) true,
    .relation (.fan (2,5,9) 6) true,
    .relation (.fan (2,6,8) 5) false,
    .relation (.fan (2,8,9) 5) true,
    .relation (.fan (2,8,9) 6) true,
    .relation (.fan (3,6,7) 5) true,
    .relation (.fan (6,7,8) 5) true,
    .relation (.fan (7,8,9) 5) true,
    .relation (.affine (0,1,2,4)) true,
    .relation (.affine (0,1,2,9)) true,
    .relation (.affine (0,1,3,4)) true,
    .relation (.affine (0,1,3,9)) true,
    .relation (.affine (0,1,6,8)) false,
    .relation (.affine (0,1,7,9)) true,
    .relation (.affine (0,2,3,4)) false,
    .relation (.affine (0,2,3,8)) true,
    .relation (.affine (0,2,7,8)) true,
    .relation (.affine (0,3,5,8)) false,
    .relation (.affine (0,3,7,8)) false,
    .relation (.affine (0,6,8,9)) false,
    .relation (.affine (1,2,3,7)) true,
    .relation (.affine (1,2,3,8)) true,
    .relation (.affine (1,2,3,9)) true,
    .relation (.affine (1,3,4,8)) false,
    .relation (.affine (1,3,7,8)) false,
    .relation (.affine (1,3,7,9)) false,
    .relation (.affine (1,4,8,9)) false,
    .relation (.affine (1,7,8,9)) true,
    .relation (.affine (2,3,4,9)) true,
    .relation (.affine (2,3,5,8)) true,
    .relation (.affine (2,3,6,8)) true,
    .relation (.affine (2,3,8,9)) true,
    .relation (.affine (2,4,8,9)) false,
    .relation (.affine (2,5,7,9)) false,
    .relation (.affine (2,6,7,8)) false,
    .relation (.affine (3,4,8,9)) false,
    .relation (.affine (3,5,7,8)) true,
    .relation (.affine (3,6,8,9)) false,
    .relation (.affine (3,7,8,9)) true,
    .relation (.affine (5,6,7,9)) true,
    .relation (.quad (0,5,3,8) [6] false) true,
    .relation (.contact 0) true,
    .relation (.contact 1) true,
    .relation (.anchorQuad false) true,
    .relation (.anchorQuad true) true,
    .envelope (.six 7 9 0 2 5 8) false [⟨(1),6,143⟩,⟨(-1),49,21⟩,⟨(-1),16,53⟩,⟨(-1),8,67⟩],
    .envelope (.six 0 3 2 5 8 9) true [⟨(-1),49,14⟩,⟨(1),68,77⟩,⟨(-1),54,10⟩,⟨(-1),50,13⟩],
    .envelope (.six 1 4 0 2 8 9) false [⟨(-1),8,34⟩,⟨(-1),54,1⟩,⟨(1),94,24⟩,⟨(-1),9,33⟩],
    .envelope (.six 1 3 2 4 8 9) true [⟨(-1),45,32⟩,⟨(-1),63,23⟩,⟨(1),126,29⟩,⟨(-1),46,31⟩],
    .envelope (.six 5 7 1 2 4 8) false [⟨(-1),24,66⟩,⟨(1),117,35⟩,⟨(-1),33,48⟩,⟨(-1),27,62⟩],
    .envelope (.six 5 7 2 4 8 9) true [⟨(1),117,67⟩,⟨(-1),63,48⟩,⟨(-1),54,62⟩,⟨(-1),46,66⟩],
    .envelope (.six 1 2 0 3 6 9) false [⟨(-1),11,28⟩,⟨(1),59,72⟩,⟨(-1),19,23⟩,⟨(1),86,25⟩],
    .envelope (.six 3 8 0 1 2 7) true [⟨(-1),0,60⟩,⟨(-1),26,13⟩,⟨(1),7,103⟩,⟨(1),74,43⟩],
    .envelope (.six 5 8 0 2 3 7) false [⟨(1),77,66⟩,⟨(-1),42,16⟩,⟨(-1),12,49⟩,⟨(-1),7,56⟩],
    .envelope (.six 2 9 0 3 6 7) true [⟨(-1),11,53⟩,⟨(-1),57,9⟩,⟨(1),89,44⟩,⟨(-1),12,51⟩],
    .envelope (.plucker ⟨1,0,2,8,9⟩) false [⟨(1),28,75⟩,⟨(-1),27,4⟩,⟨(-1),39,0⟩],
    .envelope (.plucker ⟨1,0,7,8,9⟩) false [⟨(1),38,75⟩,⟨(-1),37,4⟩,⟨(-1),39,2⟩],
    .envelope (.six 5 6 0 3 7 8) true [⟨(1),84,65⟩,⟨(1),132,15⟩,⟨(-1),20,55⟩,⟨(-1),13,64⟩],
    .envelope (.plucker ⟨7,1,2,3,8⟩) false [⟨(1),52,102⟩,⟨(-1),42,37⟩,⟨(-1),60,26⟩],
    .envelope (.six 1 7 2 3 5 6) true [⟨(-1),40,36⟩,⟨(-1),55,26⟩,⟨(1),47,102⟩,⟨(-1),41,35⟩]]
  weights := [4,10,5,24,5,2,4,5,21,16,13,9,1,2,25,5,5,6,5,4,1,6,2,5,2,4,4,29,1,1,1,8,15,2,12,1,10,1,8,11,8,2,1,1,5,15,21,9,11,10,26,7,12,56,15,38,26,100,6,5,93,12,7,32,62,11,58]
  sum := [((41412358128132337/1339524000000000),[]),((-5697/500),[167]),((489/1000),[17]),((-84/125),[67]),((-93919/1000),[258]),((489/1000),[28]),((-3071/6912),[25]),((3/1000),[58]),((1),[368]),((-157/200),[38]),((-4453/500),[36]),((-42),[68]),((321129409/893016000),[56]),((1103/3600),[568]),((117/500),[78]),((-1),[678]),((-8703/250),[127]),((-961/4000),[126]),((-69/1000),[128]),((-197/500),[235]),((303/500),[236]),((-193020041/177750000),[256]),((-6521/100),[356]),((47/125),[259]),((-8337/250),[269]),((6631/1000),[289]),((698/3125),[589]),((-29/250),[367]),((351/500),[567]),((4051/12500),[578]),((-221/250),[789]),((59/125),[579]),((-647411/2512000),[124]),((-279/500),[12]),((59/100),[14]),((-51/100),[129]),((257/1000),[29]),((-1393/500),[19]),((131/144),[134]),((199/500),[139]),((7/20),[39]),((-373/1000),[18]),((-44/125),[179]),((-29/250),[79]),((-143/1000),[23]),((-42/25),[238]),((270026881/355500000),[278]),((-509/1000),[27]),((351/1000),[358]),((-3483/125),[35]),((-3221/125),[378]),((1/1000),[37]),((37/200),[89]),((-41/250),[69]),((-2/125),[237]),((227/250),[123]),((417/1000),[137]),((-137/1000),[138]),((643651/864000),[239]),((-813/1000),[148]),((1/1000),[178]),((-6209/125),[489]),((-841/100),[149]),((421/1000),[189]),((-417/500),[249]),((1),[389]),((2398/125),[248]),((-1558/125),[279]),((-1859/500),[257]),((-8141/15625),[369]),((-21),[679]),((-21861/250),[457]),((73/500),[157])]
  box := [36,108,2,74,17,89,49,121,8,80,6,78,16,88,58,130,13,85,11,83,18,90,15,87,65,137,20,92,69,141,26,98,25,97,27,99,40,112,41,113,47,119,55,127,50,122,51,123,54,126,68,140,57,129,64,136,66,138,71,143,67,139,24,96,0,72,1,73,28,100,9,81,4,76,29,101,32,104,14,86,3,75,38,110,21,93,5,77,43,115,52,124,7,79,56,128,10,82,60,132,12,84,22,94,19,91,42,114,23,95,30,102,31,103,44,116,33,105,37,109,63,135,34,106,39,111,46,118,61,133,45,117,53,125,48,120,59,131,70,142,62,134,35,107]

theorem affinermmmmmmppmpmpm_checked : affinermmmmmmppmpmpm.check tablermmmmmmppmpmpm stagermmmmmmppmpmpm.records = true := by decide +kernel

theorem intervalrmmmmmmppmpmppm_checked : (LowerCentralSidePair.ScalarEnd.interval 624 638).check [] stagermmmmmmppmpmppm.records = true := by decide +kernel

theorem intervalrmmmmmmppmpmppp_checked : (LowerCentralSidePair.ScalarEnd.interval 229 231).check [] stagermmmmmmppmpmppp.records = true := by decide +kernel

theorem intervalrmmmmmmppmppmmm_checked : (LowerCentralSidePair.ScalarEnd.interval 847 844).check [] stagermmmmmmppmppmmm.records = true := by decide +kernel

def affinermmmmmmppmppmmp : AffineTerminal where
  factors := [.relation (.affine (1,2,3,4)) false,
    .relation (.affine (1,2,3,8)) true,
    .relation (.affine (1,2,3,9)) true,
    .relation (.affine (1,2,8,9)) true,
    .relation (.affine (1,3,4,8)) false,
    .relation (.affine (1,3,4,9)) false,
    .relation (.affine (1,4,8,9)) true,
    .relation (.affine (2,3,8,9)) false,
    .relation (.affine (2,4,8,9)) false,
    .relation (.anchorQuad false) true,
    .envelope (.six 8 9 1 2 3 4) true [⟨(-1),16,54⟩,⟨(-1),629,612⟩,⟨(1),126,626⟩,⟨(-1),632,623⟩],
    .envelope (.six 1 3 2 4 8 9) true [⟨(-1),621,611⟩,⟨(-1),54,16⟩,⟨(1),626,126⟩,⟨(-1),618,616⟩],
    .envelope (.six 2 8 1 3 4 9) true [⟨(1),126,626⟩,⟨(-1),43,614⟩,⟨(-1),26,34⟩,⟨(-1),611,621⟩],
    .envelope (.plucker ⟨4,1,2,7,8⟩) false [⟨(1),621,633⟩,⟨(-1),620,622⟩,⟨(-1),635,632⟩],
    .envelope (.plucker ⟨4,1,7,8,9⟩) true [⟨(1),82,622⟩,⟨(-1),635,26⟩,⟨(-1),54,630⟩]]
  weights := [7,17,19,18,2,6,3,19,17,14,63,100,13,1,2]
  sum := [((692442857049131471/51192000000000000),[]),((21763/62500),[234]),((-159/1000),[123]),((24699/500000),[124]),((1472467/31250),[134]),((-37209/1000),[238]),((-209/1000),[128]),((-2127/5000),[138]),((-37),[129]),((193283/500000),[139]),((-18/125),[289]),((-576429/1000000),[189]),((-2),[348]),((310609807/2047680000),[148]),((67291/500000),[349]),((-6631777/500000),[149]),((-31916103/250000),[489]),((56729/200000),[389]),((-114231/250000),[248]),((1431/10000),[249]),((-98983/1000000),[247]),((-96617/200000),[478]),((15909/500000),[147]),((98983/500000),[479])]
  box := [629,72,16,63,632,636,627,126,34,73,614,66,616,634,20,67,611,628,626,77,612,631,42,79,622,610,43,617,26,70,54,625,623,80,621,76,618,613,620,75,635,81,630,633,619,82]

theorem affinermmmmmmppmppmmp_checked : affinermmmmmmppmppmmp.check tablermmmmmmppmppmmp stagermmmmmmppmppmmp.records = true := by decide +kernel

def affinermmmmmmppmppmpm : AffineTerminal where
  factors := [.relation (.fan (0,1,7) 6) false,
    .relation (.fan (0,2,3) 5) true,
    .relation (.fan (0,2,4) 6) true,
    .relation (.fan (0,4,5) 6) false,
    .relation (.fan (1,2,4) 6) true,
    .relation (.fan (1,2,5) 6) true,
    .relation (.fan (1,2,9) 6) true,
    .relation (.fan (2,3,8) 5) true,
    .relation (.fan (2,3,9) 5) true,
    .relation (.fan (2,7,8) 5) true,
    .relation (.fan (3,7,9) 5) false,
    .relation (.fan (4,7,9) 5) false,
    .relation (.fan (7,8,9) 5) true,
    .relation (.affine (0,1,2,3)) true,
    .relation (.affine (0,1,2,4)) true,
    .relation (.affine (0,1,2,6)) true,
    .relation (.affine (0,1,2,7)) true,
    .relation (.affine (0,1,3,8)) true,
    .relation (.affine (0,1,3,9)) true,
    .relation (.affine (0,1,4,9)) false,
    .relation (.affine (0,1,7,9)) false,
    .relation (.affine (0,2,3,4)) true,
    .relation (.affine (0,2,3,7)) true,
    .relation (.affine (0,2,3,8)) true,
    .relation (.affine (0,2,4,8)) true,
    .relation (.affine (0,3,4,5)) true,
    .relation (.affine (0,3,7,9)) false,
    .relation (.affine (0,4,6,8)) true,
    .relation (.affine (0,4,7,8)) false,
    .relation (.affine (0,4,7,9)) false,
    .relation (.affine (0,5,6,7)) false,
    .relation (.affine (0,5,7,9)) false,
    .relation (.affine (0,7,8,9)) true,
    .relation (.affine (1,2,3,9)) false,
    .relation (.affine (1,2,4,5)) true,
    .relation (.affine (1,3,4,9)) true,
    .relation (.affine (1,3,7,8)) true,
    .relation (.affine (1,3,8,9)) true,
    .relation (.affine (1,4,5,9)) false,
    .relation (.affine (1,4,6,7)) false,
    .relation (.affine (1,4,7,8)) false,
    .relation (.affine (1,4,7,9)) false,
    .relation (.affine (1,5,6,7)) false,
    .relation (.affine (1,5,7,9)) false,
    .relation (.affine (2,3,4,7)) false,
    .relation (.affine (2,3,4,8)) false,
    .relation (.affine (2,3,4,9)) false,
    .relation (.affine (2,3,5,7)) false,
    .relation (.affine (2,4,5,6)) false,
    .relation (.affine (2,4,5,8)) false,
    .relation (.affine (2,5,6,7)) false,
    .relation (.affine (2,5,7,9)) false,
    .relation (.affine (2,5,8,9)) false,
    .relation (.affine (3,4,5,8)) false,
    .relation (.affine (3,4,5,9)) false,
    .relation (.affine (3,4,7,8)) false,
    .relation (.affine (3,4,7,9)) false,
    .relation (.affine (3,4,8,9)) false,
    .relation (.affine (3,5,8,9)) false,
    .relation (.affine (4,5,7,8)) true,
    .relation (.contact 1) true,
    .relation (.contact 2) true,
    .relation (.anchorQuad false) true,
    .relation (.anchorQuad true) true,
    .envelope (.six 0 3 4 5 7 9) false [⟨(-1),74,16⟩,⟨(-1),84,11⟩,⟨(-1),80,12⟩,⟨(1),76,101⟩],
    .envelope (.plucker ⟨2,0,1,3,5⟩) true [⟨(1),29,94⟩,⟨(-1),48,0⟩,⟨(-1),31,5⟩],
    .envelope (.six 2 3 1 4 7 8) true [⟨(-1),39,50⟩,⟨(-1),79,29⟩,⟨(1),132,47⟩,⟨(-1),40,49⟩],
    .envelope (.plucker ⟨1,2,3,4,9⟩) false [⟨(1),117,38⟩,⟨(-1),29,41⟩,⟨(-1),34,35⟩],
    .envelope (.six 8 9 1 2 3 4) true [⟨(-1),29,81⟩,⟨(-1),47,46⟩,⟨(1),35,150⟩,⟨(-1),30,72⟩],
    .envelope (.six 0 8 1 2 6 9) false [⟨(-1),32,28⟩,⟨(-1),60,4⟩,⟨(1),44,97⟩,⟨(-1),34,25⟩],
    .envelope (.six 0 3 4 5 6 7) true [⟨(1),73,101⟩,⟨(-1),82,11⟩,⟨(-1),77,12⟩,⟨(-1),74,13⟩],
    .envelope (.six 1 2 0 4 7 9) true [⟨(-1),106,121⟩,⟨(-1),167,87⟩,⟨(1),114,30⟩,⟨(-1),21,33⟩],
    .envelope (.six 5 9 0 2 7 8) true [⟨(-1),9,85⟩,⟨(-1),61,24⟩,⟨(1),113,58⟩,⟨(-1),10,84⟩],
    .envelope (.six 0 7 1 2 3 9) true [⟨(1),29,114⟩,⟨(-1),138,90⟩,⟨(-1),38,9⟩,⟨(-1),34,14⟩],
    .envelope (.plucker ⟨2,1,3,4,5⟩) false [⟨(1),134,31⟩,⟨(-1),48,30⟩,⟨(-1),52,29⟩],
    .envelope (.plucker ⟨2,1,3,4,7⟩) false [⟨(-1),53,29⟩,⟨(1),134,33⟩,⟨(1),49,117⟩],
    .envelope (.plucker ⟨3,2,4,8,9⟩) false [⟨(1),134,72⟩,⟨(-1),50,66⟩,⟨(-1),51,65⟩],
    .envelope (.six 1 2 0 3 7 9) true [⟨(-1),14,34⟩,⟨(-1),158,87⟩,⟨(1),114,29⟩,⟨(-1),16,33⟩],
    .envelope (.six 4 5 0 3 7 8) true [⟨(-1),14,75⟩,⟨(-1),70,17⟩,⟨(1),113,64⟩,⟨(-1),15,74⟩],
    .envelope (.six 2 6 0 5 7 9) false [⟨(-1),23,60⟩,⟨(-1),84,8⟩,⟨(1),114,56⟩,⟨(-1),24,59⟩],
    .envelope (.plucker ⟨4,1,2,8,9⟩) true [⟨(1),142,40⟩,⟨(-1),54,41⟩,⟨(-1),81,30⟩],
    .envelope (.six 5 6 0 1 3 7) true [⟨(-1),1,82⟩,⟨(1),123,22⟩,⟨(1),101,42⟩,⟨(-1),3,67⟩],
    .envelope (.six 0 6 1 3 4 8) false [⟨(-1),35,25⟩,⟨(-1),65,2⟩,⟨(-1),40,13⟩,⟨(1),124,18⟩],
    .envelope (.six 5 7 0 3 4 8) true [⟨(1),98,83⟩,⟨(-1),65,23⟩,⟨(-1),20,68⟩,⟨(-1),15,74⟩],
    .envelope (.six 7 9 2 3 5 8) true [⟨(-1),48,86⟩,⟨(1),69,149⟩,⟨(-1),57,71⟩,⟨(1),137,84⟩]]
  weights := [29,425,48,75,20,41,313,135,141,40,68,421,39,78,2,63,117,34,39,23,16,61,86,10,10,42,78,101,81,80,29,54,34,82,2,643,5,6,2,20,139,14,2,2,177,94,29,78,68,75,43,5,2,42,259,96,81,545,50,16,489,25,367,284,1000,613,478,942,22,363,210,205,142,188,210,255,966,87,363,154,307,57,358,110,53]
  sum := [((194108803668334470677/401857200000000000),[]),((-51),[167]),((-565121/900000),[17]),((353/500),[16]),((-454693/500),[235]),((-27/1000),[23]),((211/500),[25]),((-72059/100),[35]),((-1),[24]),((339/500),[26]),((103/125),[46]),((71/240),[456]),((-759/1000),[45]),((-7559271751/118500000),[56]),((-1878233/10368000),[124]),((-470759/1000),[126]),((8947/41472),[256]),((-147/1000),[125]),((-253/2400),[156]),((-361081/1000),[269]),((569/4800),[129]),((79/125),[169]),((729/1000),[238]),((-266787/1000),[258]),((-204064961/282600000),[358]),((-27/100),[239]),((190591/3768000),[259]),((191/500),[278]),((-1389/6250),[578]),((140731/125000),[379]),((-23/100),[357]),((-139977389/157000),[579]),((-99/3125),[479]),((-835497/1000),[457]),((13/36),[459]),((71/1000),[789]),((-103/500),[589]),((530113429/1296000000),[123]),((433328293/5119200000),[12]),((-301/1000),[13]),((-99/500),[127]),((31/100),[27]),((147/500),[138]),((11/1000),[38]),((241/1000),[18]),((29539/62500),[139]),((-273/1000),[39]),((-299/1000),[149]),((-39/200),[49]),((367/1000),[79]),((-16639/18000),[234]),((7/10),[34]),((-3841/25000),[237]),((-653/1000),[37]),((553/1000),[28]),((449/1000),[248]),((-23/100),[48]),((-807359/2512000),[345]),((-101),[468]),((-33571/1000),[68]),((67/250),[478]),((1602421/1962500),[47]),((-7/200),[78]),((56/125),[57]),((-493/1000),[567]),((3/50),[59]),((241/1000),[89]),((-37/50),[245]),((743/500),[349]),((-8641/18000),[134]),((-277/1000),[378]),((301/1000),[137]),((-319/500),[178]),((-49/100),[389]),((-69/500),[189]),((47/100),[467]),((-181/500),[147]),((-65936503/355500000),[148]),((3/100),[247]),((-19/500),[348]),((-449/1000),[249]),((-277/1000),[458]),((17/500),[267]),((-71/1000),[279]),((23/500),[289]),((-645921/1000),[489]),((-6603/125),[36]),((-15903/1000),[356])]
  box := [43,130,3,90,2,89,48,135,5,92,7,94,12,99,6,93,8,95,18,105,73,160,17,104,22,109,30,117,32,119,56,143,31,118,42,129,60,147,34,121,44,131,50,137,57,144,69,156,51,138,58,145,61,148,83,170,71,158,68,155,84,171,80,167,74,161,76,163,86,173,85,172,29,116,0,87,1,88,33,120,9,96,37,124,15,102,4,91,38,125,16,103,41,128,21,108,27,114,47,134,11,98,49,136,14,101,10,97,54,141,20,107,64,151,78,165,25,112,79,166,19,106,26,113,23,110,82,169,24,111,28,115,52,139,66,153,35,122,70,157,36,123,45,132,72,159,46,133,77,164,39,126,40,127,53,140,65,152,55,142,75,162,59,146,62,149,63,150,81,168,13,100,67,154]

theorem affinermmmmmmppmppmpm_checked : affinermmmmmmppmppmpm.check tablermmmmmmppmppmpm stagermmmmmmppmppmpm.records = true := by decide +kernel

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
