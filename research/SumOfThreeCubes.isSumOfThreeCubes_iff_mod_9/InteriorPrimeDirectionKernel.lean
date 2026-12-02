import InteriorPrimeDirectionPrimes
import HighPrimeDirectionTheorem
/-! Exact prime, height and Sylvester certificates for an interior prime
direction in each hard local source class. -/
namespace ThreeCubesResearch.InteriorDirectionKernel
open HighPrimeDirectionKernel (hard residueTest)
set_option maxRecDepth 25000
set_option maxHeartbeats 10000000

def height (u h : ℤ) := max (abs u) (max (abs (3-u)) (abs (3*h)))
structure Row where
  q : ℕ
  u : ℤ
  h : ℤ
  primality : q.Prime
  large : 1000000 < q
  primitive : u%3≠0
  level : u^3+(3-u)^3+(3*h)^3=9*(q:ℤ)
  shape : (height u h)^3≤(q:ℤ)^2 ∧ (q:ℤ)^2≤4*(height u h)^3

structure Form where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  F : ℤ

def form (r : Row) : Form :=
  let x := r.u
  let y := 3-x
  let z := 3*r.h
  let a := x^2+y^2
  let b := x^2-y^2
  let c := z^2
  let q : ℤ := r.q
  ⟨a^2-36*q,a*b-12*q*(x-y),a*c,b^2-36*q,b*c,c^2-12*q*z⟩

def Form.scale (k : ℤ) (f : Form) : Form := ⟨k*f.A,k*f.B,k*f.C,k*f.D,k*f.E,k*f.F⟩
def Form.add (f g : Form) : Form := ⟨f.A+g.A,f.B+g.B,f.C+g.C,f.D+g.D,f.E+g.E,f.F+g.F⟩
def merged (a b c : Row) : Form :=
  let H := fun r : Row => (height r.u r.h)^2
  ((Form.scale (H b*H c) (form a)).add (Form.scale (H c*H a) (form b))).add
    (Form.scale (H a*H b) (form c))
def Form.det (f : Form) : ℤ := f.A*f.D*f.F+2*f.B*f.C*f.E-f.A*f.E^2-f.D*f.C^2-f.F*f.B^2
def Form.positive (f : Form) : Prop := 0<f.A ∧ 0<f.A*f.D-f.B^2 ∧ 0<f.det
instance (f : Form) : Decidable f.positive := by unfold Form.positive;infer_instance

structure Triple where
  a : Row
  b : Row
  c : Row
  sylvester : (merged a b c).positive

def covers (T : Triple) (b c : ℕ) : Bool :=
  let test := fun x : Row => residueTest x.q x.u x.h b c
  test T.a && test T.b && test T.c

private def r0 : Row := ⟨513055429,(-489250),(-4302),InteriorCatalogPrimes.p513055429,by decide,by decide,by decide,by decide⟩
private def r1 : Row := ⟨11941702783,3989276,(-17436),InteriorCatalogPrimes.p11941702783,by decide,by decide,by decide,by decide⟩
private def r2 : Row := ⟨24880472719,(-6507100),(-24162),InteriorCatalogPrimes.p24880472719,by decide,by decide,by decide,by decide⟩
private def r3 : Row := ⟨21278043103,(-5859961),(-22532),InteriorCatalogPrimes.p21278043103,by decide,by decide,by decide,by decide⟩
private def r4 : Row := ⟨715533529,(-611854),(-4994),InteriorCatalogPrimes.p715533529,by decide,by decide,by decide,by decide⟩
private def r5 : Row := ⟨40041550723,(-8933029),(-29846),InteriorCatalogPrimes.p40041550723,by decide,by decide,by decide,by decide⟩
private def r6 : Row := ⟨10589162959,(-3680468),(-16524),InteriorCatalogPrimes.p10589162959,by decide,by decide,by decide,by decide⟩
private def r7 : Row := ⟨190734139,(-253160),(-2772),InteriorCatalogPrimes.p190734139,by decide,by decide,by decide,by decide⟩
private def r8 : Row := ⟨2809334989,1519885,(-9162),InteriorCatalogPrimes.p2809334989,by decide,by decide,by decide,by decide⟩
private def r9 : Row := ⟨18093229501,(-5262890),(-20974),InteriorCatalogPrimes.p18093229501,by decide,by decide,by decide,by decide⟩
private def r10 : Row := ⟨11989259851,(-3998885),(-17464),InteriorCatalogPrimes.p11989259851,by decide,by decide,by decide,by decide⟩
private def r11 : Row := ⟨3949959523,(-1907357),(-10660),InteriorCatalogPrimes.p3949959523,by decide,by decide,by decide,by decide⟩
private def r12 : Row := ⟨17604778813,5166101,(-20716),InteriorCatalogPrimes.p17604778813,by decide,by decide,by decide,by decide⟩
private def r13 : Row := ⟨22248808459,(-6037144),(-22984),InteriorCatalogPrimes.p22248808459,by decide,by decide,by decide,by decide⟩
private def r14 : Row := ⟨6878759299,(-2761045),(-13642),InteriorCatalogPrimes.p6878759299,by decide,by decide,by decide,by decide⟩
private def r15 : Row := ⟨36619908331,(-8416517),(-28684),InteriorCatalogPrimes.p36619908331,by decide,by decide,by decide,by decide⟩
private def r16 : Row := ⟨1887958057,1166098,(-7678),InteriorCatalogPrimes.p1887958057,by decide,by decide,by decide,by decide⟩
private def r17 : Row := ⟨38387191,(-87089),(-1360),InteriorCatalogPrimes.p38387191,by decide,by decide,by decide,by decide⟩
private def r18 : Row := ⟨20445896677,5706958,(-22138),InteriorCatalogPrimes.p20445896677,by decide,by decide,by decide,by decide⟩
private def r19 : Row := ⟨29012373211,7206520,(-25864),InteriorCatalogPrimes.p29012373211,by decide,by decide,by decide,by decide⟩
private def r20 : Row := ⟨13675109863,4366948,(-18520),InteriorCatalogPrimes.p13675109863,by decide,by decide,by decide,by decide⟩
private def r21 : Row := ⟨1142111947,(-834413),(-6142),InteriorCatalogPrimes.p1142111947,by decide,by decide,by decide,by decide⟩
private def r22 : Row := ⟨29812491229,(-7337291),(-26176),InteriorCatalogPrimes.p29812491229,by decide,by decide,by decide,by decide⟩
private def r23 : Row := ⟨30627588163,(-7473920),(-26500),InteriorCatalogPrimes.p30627588163,by decide,by decide,by decide,by decide⟩
private def r24 : Row := ⟨16976874703,5043172,(-20386),InteriorCatalogPrimes.p16976874703,by decide,by decide,by decide,by decide⟩
private def r25 : Row := ⟨1137385813,831973,(-6130),InteriorCatalogPrimes.p1137385813,by decide,by decide,by decide,by decide⟩
private def r26 : Row := ⟨14552763943,(-4550684),(-19036),InteriorCatalogPrimes.p14552763943,by decide,by decide,by decide,by decide⟩
private def r27 : Row := ⟨26141520289,(-6723158),(-24694),InteriorCatalogPrimes.p26141520289,by decide,by decide,by decide,by decide⟩
private def r28 : Row := ⟨22682449579,6115315,(-23182),InteriorCatalogPrimes.p22682449579,by decide,by decide,by decide,by decide⟩
private def r29 : Row := ⟨15869364241,4820017,(-19780),InteriorCatalogPrimes.p15869364241,by decide,by decide,by decide,by decide⟩
private def r30 : Row := ⟨12894869173,(-4198307),(-18040),InteriorCatalogPrimes.p12894869173,by decide,by decide,by decide,by decide⟩
private def r31 : Row := ⟨34715803,81400,(-1300),InteriorCatalogPrimes.p34715803,by decide,by decide,by decide,by decide⟩
private def r32 : Row := ⟨19246668907,5481139,(-21550),InteriorCatalogPrimes.p19246668907,by decide,by decide,by decide,by decide⟩
private def r33 : Row := ⟨2779856257,1508953,(-9118),InteriorCatalogPrimes.p2779856257,by decide,by decide,by decide,by decide⟩
private def r34 : Row := ⟨17620490101,(-5170586),(-20728),InteriorCatalogPrimes.p17620490101,by decide,by decide,by decide,by decide⟩
private def r35 : Row := ⟨20869566007,(-5788337),(-22348),InteriorCatalogPrimes.p20869566007,by decide,by decide,by decide,by decide⟩
private def r36 : Row := ⟨1401618073,957010,(-6730),InteriorCatalogPrimes.p1401618073,by decide,by decide,by decide,by decide⟩
private def r37 : Row := ⟨12174169279,4040167,(-17584),InteriorCatalogPrimes.p12174169279,by decide,by decide,by decide,by decide⟩
private def r38 : Row := ⟨18232182751,(-5287748),(-21040),InteriorCatalogPrimes.p18232182751,by decide,by decide,by decide,by decide⟩
private def r39 : Row := ⟨6710695543,2716852,(-13496),InteriorCatalogPrimes.p6710695543,by decide,by decide,by decide,by decide⟩
private def r40 : Row := ⟨11667408427,(-3928352),(-17258),InteriorCatalogPrimes.p11667408427,by decide,by decide,by decide,by decide⟩
private def r41 : Row := ⟨8476248367,3174412,(-14972),InteriorCatalogPrimes.p8476248367,by decide,by decide,by decide,by decide⟩
private def r42 : Row := ⟨795806911,(-656465),(-5234),InteriorCatalogPrimes.p795806911,by decide,by decide,by decide,by decide⟩
private def r43 : Row := ⟨75089269,136093,(-1832),InteriorCatalogPrimes.p75089269,by decide,by decide,by decide,by decide⟩
private def r44 : Row := ⟨26776852273,(-6832886),(-24962),InteriorCatalogPrimes.p26776852273,by decide,by decide,by decide,by decide⟩
private def r45 : Row := ⟨5440722601,2361026,(-12290),InteriorCatalogPrimes.p5440722601,by decide,by decide,by decide,by decide⟩
private def r46 : Row := ⟨1444293427,(-975832),(-6818),InteriorCatalogPrimes.p1444293427,by decide,by decide,by decide,by decide⟩
private def r47 : Row := ⟨14310680233,(-4500583),(-18896),InteriorCatalogPrimes.p14310680233,by decide,by decide,by decide,by decide⟩
private def r48 : Row := ⟨7720071673,(-2981815),(-14360),InteriorCatalogPrimes.p7720071673,by decide,by decide,by decide,by decide⟩
private def r49 : Row := ⟨18571748647,(-5354980),(-21218),InteriorCatalogPrimes.p18571748647,by decide,by decide,by decide,by decide⟩
private def r50 : Row := ⟨64002343,(-122308),(-1706),InteriorCatalogPrimes.p64002343,by decide,by decide,by decide,by decide⟩
private def r51 : Row := ⟨1702800973,1089086,(-7336),InteriorCatalogPrimes.p1702800973,by decide,by decide,by decide,by decide⟩
private def r52 : Row := ⟨9811715779,3498944,(-15976),InteriorCatalogPrimes.p9811715779,by decide,by decide,by decide,by decide⟩
private def r53 : Row := ⟨20440154503,(-5704636),(-22132),InteriorCatalogPrimes.p20440154503,by decide,by decide,by decide,by decide⟩
private def r54 : Row := ⟨18212574901,(-5283226),(-21028),InteriorCatalogPrimes.p18212574901,by decide,by decide,by decide,by decide⟩
private def r55 : Row := ⟨25007700541,(-6528115),(-24214),InteriorCatalogPrimes.p25007700541,by decide,by decide,by decide,by decide⟩
private def r56 : Row := ⟨1662521521,(-1071766),(-7258),InteriorCatalogPrimes.p1662521521,by decide,by decide,by decide,by decide⟩
private def r57 : Row := ⟨15125774941,4667342,(-19360),InteriorCatalogPrimes.p15125774941,by decide,by decide,by decide,by decide⟩
private def r58 : Row := ⟨428044753,(-433750),(-3970),InteriorCatalogPrimes.p428044753,by decide,by decide,by decide,by decide⟩
private def r59 : Row := ⟨3186579349,(-1654123),(-9694),InteriorCatalogPrimes.p3186579349,by decide,by decide,by decide,by decide⟩
private def r60 : Row := ⟨4888884829,2199293,(-11722),InteriorCatalogPrimes.p4888884829,by decide,by decide,by decide,by decide⟩
private def r61 : Row := ⟨34715803,(-81397),(-1300),InteriorCatalogPrimes.p34715803,by decide,by decide,by decide,by decide⟩
private def r62 : Row := ⟨1337677897,927737,(-6592),InteriorCatalogPrimes.p1337677897,by decide,by decide,by decide,by decide⟩
private def r63 : Row := ⟨7938483307,3038672,(-14542),InteriorCatalogPrimes.p7938483307,by decide,by decide,by decide,by decide⟩
private def r64 : Row := ⟨26649901051,(-6811549),(-24910),InteriorCatalogPrimes.p26649901051,by decide,by decide,by decide,by decide⟩
private def r65 : Row := ⟨16158780277,(-4879339),(-19942),InteriorCatalogPrimes.p16158780277,by decide,by decide,by decide,by decide⟩
private def r66 : Row := ⟨1173830257,(-850351),(-6220),InteriorCatalogPrimes.p1173830257,by decide,by decide,by decide,by decide⟩
private def r67 : Row := ⟨694511821,599045,(-4924),InteriorCatalogPrimes.p694511821,by decide,by decide,by decide,by decide⟩
private def r68 : Row := ⟨31833883,(-76936),(-1252),InteriorCatalogPrimes.p31833883,by decide,by decide,by decide,by decide⟩
private def r69 : Row := ⟨32208942721,(-7726582),(-27094),InteriorCatalogPrimes.p32208942721,by decide,by decide,by decide,by decide⟩
private def r70 : Row := ⟨16499389801,(-4947751),(-20128),InteriorCatalogPrimes.p16499389801,by decide,by decide,by decide,by decide⟩
private def r71 : Row := ⟨1993649557,1210094,(-7870),InteriorCatalogPrimes.p1993649557,by decide,by decide,by decide,by decide⟩
private def r72 : Row := ⟨15638080849,(-4774039),(-19654),InteriorCatalogPrimes.p15638080849,by decide,by decide,by decide,by decide⟩
private def r73 : Row := ⟨23240053861,6215285,(-23434),InteriorCatalogPrimes.p23240053861,by decide,by decide,by decide,by decide⟩
private def r74 : Row := ⟨28473395317,(-7116442),(-25648),InteriorCatalogPrimes.p28473395317,by decide,by decide,by decide,by decide⟩
private def r75 : Row := ⟨1221462001,873002,(-6330),InteriorCatalogPrimes.p1221462001,by decide,by decide,by decide,by decide⟩
private def r76 : Row := ⟨8359950007,(-3145201),(-14880),InteriorCatalogPrimes.p8359950007,by decide,by decide,by decide,by decide⟩
private def r77 : Row := ⟨31920571,77123,(-1254),InteriorCatalogPrimes.p31920571,by decide,by decide,by decide,by decide⟩
private def r78 : Row := ⟨9447082921,(-3411286),(-15708),InteriorCatalogPrimes.p9447082921,by decide,by decide,by decide,by decide⟩
private def r79 : Row := ⟨591364099,538112,(-4584),InteriorCatalogPrimes.p591364099,by decide,by decide,by decide,by decide⟩
private def r80 : Row := ⟨9989243101,3541070,(-16104),InteriorCatalogPrimes.p9989243101,by decide,by decide,by decide,by decide⟩
private def r81 : Row := ⟨26900974531,(-6854245),(-25014),InteriorCatalogPrimes.p26900974531,by decide,by decide,by decide,by decide⟩
private def r82 : Row := ⟨37712063269,8584301,(-29064),InteriorCatalogPrimes.p37712063269,by decide,by decide,by decide,by decide⟩
private def r83 : Row := ⟨29274732811,7250024,(-25968),InteriorCatalogPrimes.p29274732811,by decide,by decide,by decide,by decide⟩
private def r84 : Row := ⟨1221462001,(-872999),(-6330),InteriorCatalogPrimes.p1221462001,by decide,by decide,by decide,by decide⟩
private def r85 : Row := ⟨10627656139,3690496,(-16554),InteriorCatalogPrimes.p10627656139,by decide,by decide,by decide,by decide⟩
private def r86 : Row := ⟨18329458843,5306608,(-21090),InteriorCatalogPrimes.p18329458843,by decide,by decide,by decide,by decide⟩
private def r87 : Row := ⟨5633861743,2417716,(-12486),InteriorCatalogPrimes.p5633861743,by decide,by decide,by decide,by decide⟩
private def r88 : Row := ⟨143376859,(-209357),(-2442),InteriorCatalogPrimes.p143376859,by decide,by decide,by decide,by decide⟩
private def r89 : Row := ⟨39251335303,8816572,(-29586),InteriorCatalogPrimes.p39251335303,by decide,by decide,by decide,by decide⟩
private def r90 : Row := ⟨9447082921,3411289,(-15708),InteriorCatalogPrimes.p9447082921,by decide,by decide,by decide,by decide⟩
private def r91 : Row := ⟨26692382071,(-6817292),(-24924),InteriorCatalogPrimes.p26692382071,by decide,by decide,by decide,by decide⟩
private def r92 : Row := ⟨272848033,321634,(-3252),InteriorCatalogPrimes.p272848033,by decide,by decide,by decide,by decide⟩
private def r93 : Row := ⟨10409683003,(-3639125),(-16400),InteriorCatalogPrimes.p10409683003,by decide,by decide,by decide,by decide⟩
private def r94 : Row := ⟨6169917337,2567905,(-12998),InteriorCatalogPrimes.p6169917337,by decide,by decide,by decide,by decide⟩
private def r95 : Row := ⟨23008144561,6173962,(-23330),InteriorCatalogPrimes.p23008144561,by decide,by decide,by decide,by decide⟩
private def r96 : Row := ⟨291724171,(-336269),(-3350),InteriorCatalogPrimes.p291724171,by decide,by decide,by decide,by decide⟩
private def r97 : Row := ⟨1833142651,(-1143848),(-7580),InteriorCatalogPrimes.p1833142651,by decide,by decide,by decide,by decide⟩
private def r98 : Row := ⟨34900767079,(-8152985),(-28082),InteriorCatalogPrimes.p34900767079,by decide,by decide,by decide,by decide⟩
private def r99 : Row := ⟨26776852273,6832889,(-24962),InteriorCatalogPrimes.p26776852273,by decide,by decide,by decide,by decide⟩
private def r100 : Row := ⟨381377863,(-402364),(-3776),InteriorCatalogPrimes.p381377863,by decide,by decide,by decide,by decide⟩
private def r101 : Row := ⟨6372348013,(-2624995),(-13190),InteriorCatalogPrimes.p6372348013,by decide,by decide,by decide,by decide⟩
private def r102 : Row := ⟨13565847223,4340807,(-18446),InteriorCatalogPrimes.p13565847223,by decide,by decide,by decide,by decide⟩
private def r103 : Row := ⟨29449581607,(-7281028),(-26042),InteriorCatalogPrimes.p29449581607,by decide,by decide,by decide,by decide⟩
private def r104 : Row := ⟨10196312653,3589325,(-16250),InteriorCatalogPrimes.p10196312653,by decide,by decide,by decide,by decide⟩
private def r105 : Row := ⟨8208996841,(-3107239),(-14760),InteriorCatalogPrimes.p8208996841,by decide,by decide,by decide,by decide⟩
private def r106 : Row := ⟨805459843,660611,(-5256),InteriorCatalogPrimes.p805459843,by decide,by decide,by decide,by decide⟩
private def r107 : Row := ⟨8030619523,(-3061888),(-14616),InteriorCatalogPrimes.p8030619523,by decide,by decide,by decide,by decide⟩
private def r108 : Row := ⟨454895557,451894,(-4080),InteriorCatalogPrimes.p454895557,by decide,by decide,by decide,by decide⟩
private def r109 : Row := ⟨783984283,649336,(-5196),InteriorCatalogPrimes.p783984283,by decide,by decide,by decide,by decide⟩
private def r110 : Row := ⟨18284838667,5299816,(-21072),InteriorCatalogPrimes.p18284838667,by decide,by decide,by decide,by decide⟩
private def r111 : Row := ⟨21069708883,(-5824112),(-22440),InteriorCatalogPrimes.p21069708883,by decide,by decide,by decide,by decide⟩
private def r112 : Row := ⟨486956203,(-472973),(-4206),InteriorCatalogPrimes.p486956203,by decide,by decide,by decide,by decide⟩
private def r113 : Row := ⟨2254687081,(-1312943),(-8310),InteriorCatalogPrimes.p2254687081,by decide,by decide,by decide,by decide⟩
private def r114 : Row := ⟨14996429863,(-4642052),(-19290),InteriorCatalogPrimes.p14996429863,by decide,by decide,by decide,by decide⟩
private def r115 : Row := ⟨102159133,166990,(-2100),InteriorCatalogPrimes.p102159133,by decide,by decide,by decide,by decide⟩
private def r116 : Row := ⟨753351433,(-632543),(-5106),InteriorCatalogPrimes.p753351433,by decide,by decide,by decide,by decide⟩
private def r117 : Row := ⟨72293167,(-132764),(-1802),InteriorCatalogPrimes.p72293167,by decide,by decide,by decide,by decide⟩
private def r118 : Row := ⟨20755665289,(-5764271),(-22286),InteriorCatalogPrimes.p20755665289,by decide,by decide,by decide,by decide⟩
private def r119 : Row := ⟨17267679811,(-5100413),(-20540),InteriorCatalogPrimes.p17267679811,by decide,by decide,by decide,by decide⟩
private def r120 : Row := ⟨174670003,238792,(-2666),InteriorCatalogPrimes.p174670003,by decide,by decide,by decide,by decide⟩
private def r121 : Row := ⟨10591355179,3681139,(-16526),InteriorCatalogPrimes.p10591355179,by decide,by decide,by decide,by decide⟩
private def r122 : Row := ⟨151313059,(-217373),(-2504),InteriorCatalogPrimes.p151313059,by decide,by decide,by decide,by decide⟩
private def r123 : Row := ⟨10591355179,(-3681136),(-16526),InteriorCatalogPrimes.p10591355179,by decide,by decide,by decide,by decide⟩
private def r124 : Row := ⟨11567832517,3905846,(-17192),InteriorCatalogPrimes.p11567832517,by decide,by decide,by decide,by decide⟩
private def r125 : Row := ⟨8931757321,(-3285703),(-15320),InteriorCatalogPrimes.p8931757321,by decide,by decide,by decide,by decide⟩
private def r126 : Row := ⟨12632106673,(-4141198),(-17876),InteriorCatalogPrimes.p12632106673,by decide,by decide,by decide,by decide⟩
private def r127 : Row := ⟨25463300257,6607529,(-24410),InteriorCatalogPrimes.p25463300257,by decide,by decide,by decide,by decide⟩
private def r128 : Row := ⟨5750896429,(-2451475),(-12602),InteriorCatalogPrimes.p5750896429,by decide,by decide,by decide,by decide⟩
private def r129 : Row := ⟨15021699787,4646387,(-19302),InteriorCatalogPrimes.p15021699787,by decide,by decide,by decide,by decide⟩
private def r130 : Row := ⟨10965199879,3766988,(-16782),InteriorCatalogPrimes.p10965199879,by decide,by decide,by decide,by decide⟩
private def r131 : Row := ⟨13364093971,(-4299928),(-18330),InteriorCatalogPrimes.p13364093971,by decide,by decide,by decide,by decide⟩
private def r132 : Row := ⟨24271069393,6398354,(-23892),InteriorCatalogPrimes.p24271069393,by decide,by decide,by decide,by decide⟩
private def r133 : Row := ⟨40269651049,8967170,(-29922),InteriorCatalogPrimes.p40269651049,by decide,by decide,by decide,by decide⟩
private def r134 : Row := ⟨38330894071,(-8677492),(-29274),InteriorCatalogPrimes.p38330894071,by decide,by decide,by decide,by decide⟩
private def r135 : Row := ⟨18533196217,(-5345143),(-21192),InteriorCatalogPrimes.p18533196217,by decide,by decide,by decide,by decide⟩
private def r136 : Row := ⟨17035803361,(-5055046),(-20418),InteriorCatalogPrimes.p17035803361,by decide,by decide,by decide,by decide⟩
private def r137 : Row := ⟨687889837,595037,(-4902),InteriorCatalogPrimes.p687889837,by decide,by decide,by decide,by decide⟩
private def r138 : Row := ⟨2346687523,(-1348640),(-8460),InteriorCatalogPrimes.p2346687523,by decide,by decide,by decide,by decide⟩
private def r139 : Row := ⟨12232142479,4053268,(-17622),InteriorCatalogPrimes.p12232142479,by decide,by decide,by decide,by decide⟩
private def r140 : Row := ⟨9166992031,(-3343121),(-15498),InteriorCatalogPrimes.p9166992031,by decide,by decide,by decide,by decide⟩
private def r141 : Row := ⟨491480623,(-476348),(-4226),InteriorCatalogPrimes.p491480623,by decide,by decide,by decide,by decide⟩
private def r142 : Row := ⟨8708314249,(-3231815),(-15152),InteriorCatalogPrimes.p8708314249,by decide,by decide,by decide,by decide⟩
private def r143 : Row := ⟨2493021043,1403995,(-8690),InteriorCatalogPrimes.p2493021043,by decide,by decide,by decide,by decide⟩
private def r144 : Row := ⟨4435992247,(-2061772),(-11228),InteriorCatalogPrimes.p4435992247,by decide,by decide,by decide,by decide⟩
private def r145 : Row := ⟨5620568971,(-2413069),(-12470),InteriorCatalogPrimes.p5620568971,by decide,by decide,by decide,by decide⟩
private def r146 : Row := ⟨4920071713,(-2208863),(-11756),InteriorCatalogPrimes.p4920071713,by decide,by decide,by decide,by decide⟩
private def r147 : Row := ⟨2910789727,(-1556345),(-9308),InteriorCatalogPrimes.p2910789727,by decide,by decide,by decide,by decide⟩
private def r148 : Row := ⟨25846428877,(-6673403),(-24572),InteriorCatalogPrimes.p25846428877,by decide,by decide,by decide,by decide⟩
private def r149 : Row := ⟨491480623,476351,(-4226),InteriorCatalogPrimes.p491480623,by decide,by decide,by decide,by decide⟩
private def r150 : Row := ⟨24411152179,6423272,(-23954),InteriorCatalogPrimes.p24411152179,by decide,by decide,by decide,by decide⟩
private def r151 : Row := ⟨13026413017,(-4226959),(-18122),InteriorCatalogPrimes.p13026413017,by decide,by decide,by decide,by decide⟩
private def r152 : Row := ⟨6820205563,(-2745277),(-13590),InteriorCatalogPrimes.p6820205563,by decide,by decide,by decide,by decide⟩
private def r153 : Row := ⟨33511113829,(-7933651),(-27576),InteriorCatalogPrimes.p33511113829,by decide,by decide,by decide,by decide⟩
private def r154 : Row := ⟨2325394999,(-1340044),(-8424),InteriorCatalogPrimes.p2325394999,by decide,by decide,by decide,by decide⟩
private def r155 : Row := ⟨12632106673,4141201,(-17876),InteriorCatalogPrimes.p12632106673,by decide,by decide,by decide,by decide⟩
private def r156 : Row := ⟨3468415681,(-1749695),(-10064),InteriorCatalogPrimes.p3468415681,by decide,by decide,by decide,by decide⟩
private def r157 : Row := ⟨5922736201,2498890,(-12764),InteriorCatalogPrimes.p5922736201,by decide,by decide,by decide,by decide⟩
private def r158 : Row := ⟨17267679811,5100416,(-20540),InteriorCatalogPrimes.p17267679811,by decide,by decide,by decide,by decide⟩
private def r159 : Row := ⟨57111463,113399,(-1622),InteriorCatalogPrimes.p57111463,by decide,by decide,by decide,by decide⟩
private def r160 : Row := ⟨3612400039,(-1796833),(-10244),InteriorCatalogPrimes.p3612400039,by decide,by decide,by decide,by decide⟩
private def r161 : Row := ⟨141807943,207820,(-2430),InteriorCatalogPrimes.p141807943,by decide,by decide,by decide,by decide⟩
private def r162 : Row := ⟨11568084733,(-3905162),(-17190),InteriorCatalogPrimes.p11568084733,by decide,by decide,by decide,by decide⟩
private def r163 : Row := ⟨25543842409,6621337,(-24444),InteriorCatalogPrimes.p25543842409,by decide,by decide,by decide,by decide⟩
private def r164 : Row := ⟨14020776361,4437866,(-18720),InteriorCatalogPrimes.p14020776361,by decide,by decide,by decide,by decide⟩
private def r165 : Row := ⟨25543842409,(-6621334),(-24444),InteriorCatalogPrimes.p25543842409,by decide,by decide,by decide,by decide⟩
private def r166 : Row := ⟨16000606549,(-4847083),(-19854),InteriorCatalogPrimes.p16000606549,by decide,by decide,by decide,by decide⟩
private def t0 : Triple := ⟨r0,r1,r2,by decide⟩
private def t1 : Triple := ⟨r3,r4,r5,by decide⟩
private def t2 : Triple := ⟨r6,r7,r8,by decide⟩
private def t3 : Triple := ⟨r9,r10,r11,by decide⟩
private def t4 : Triple := ⟨r12,r13,r14,by decide⟩
private def t5 : Triple := ⟨r15,r16,r17,by decide⟩
private def t6 : Triple := ⟨r18,r19,r20,by decide⟩
private def t7 : Triple := ⟨r21,r22,r23,by decide⟩
private def t8 : Triple := ⟨r24,r25,r26,by decide⟩
private def t9 : Triple := ⟨r27,r28,r29,by decide⟩
private def t10 : Triple := ⟨r30,r31,r32,by decide⟩
private def t11 : Triple := ⟨r33,r34,r35,by decide⟩
private def t12 : Triple := ⟨r36,r37,r38,by decide⟩
private def t13 : Triple := ⟨r39,r40,r41,by decide⟩
private def t14 : Triple := ⟨r42,r43,r44,by decide⟩
private def t15 : Triple := ⟨r45,r46,r47,by decide⟩
private def t16 : Triple := ⟨r48,r49,r50,by decide⟩
private def t17 : Triple := ⟨r51,r52,r53,by decide⟩
private def t18 : Triple := ⟨r54,r55,r56,by decide⟩
private def t19 : Triple := ⟨r57,r58,r59,by decide⟩
private def t20 : Triple := ⟨r60,r61,r62,by decide⟩
private def t21 : Triple := ⟨r63,r64,r65,by decide⟩
private def t22 : Triple := ⟨r66,r67,r68,by decide⟩
private def t23 : Triple := ⟨r69,r70,r71,by decide⟩
private def t24 : Triple := ⟨r72,r73,r74,by decide⟩
private def t25 : Triple := ⟨r75,r76,r77,by decide⟩
private def t26 : Triple := ⟨r78,r79,r80,by decide⟩
private def t27 : Triple := ⟨r81,r82,r83,by decide⟩
private def t28 : Triple := ⟨r84,r85,r86,by decide⟩
private def t29 : Triple := ⟨r87,r88,r89,by decide⟩
private def t30 : Triple := ⟨r90,r91,r92,by decide⟩
private def t31 : Triple := ⟨r93,r94,r95,by decide⟩
private def t32 : Triple := ⟨r96,r97,r98,by decide⟩
private def t33 : Triple := ⟨r99,r100,r101,by decide⟩
private def t34 : Triple := ⟨r102,r103,r104,by decide⟩
private def t35 : Triple := ⟨r105,r106,r107,by decide⟩
private def t36 : Triple := ⟨r108,r109,r110,by decide⟩
private def t37 : Triple := ⟨r111,r112,r113,by decide⟩
private def t38 : Triple := ⟨r114,r115,r116,by decide⟩
private def t39 : Triple := ⟨r117,r118,r119,by decide⟩
private def t40 : Triple := ⟨r120,r121,r122,by decide⟩
private def t41 : Triple := ⟨r123,r124,r125,by decide⟩
private def t42 : Triple := ⟨r126,r127,r128,by decide⟩
private def t43 : Triple := ⟨r129,r130,r131,by decide⟩
private def t44 : Triple := ⟨r132,r133,r134,by decide⟩
private def t45 : Triple := ⟨r135,r136,r137,by decide⟩
private def t46 : Triple := ⟨r138,r139,r140,by decide⟩
private def t47 : Triple := ⟨r141,r142,r143,by decide⟩
private def t48 : Triple := ⟨r144,r145,r3,by decide⟩
private def t49 : Triple := ⟨r146,r147,r148,by decide⟩
private def t50 : Triple := ⟨r149,r150,r151,by decide⟩
private def t51 : Triple := ⟨r152,r153,r154,by decide⟩
private def t52 : Triple := ⟨r155,r156,r157,by decide⟩
private def t53 : Triple := ⟨r158,r159,r160,by decide⟩
private def t54 : Triple := ⟨r161,r162,r163,by decide⟩
private def t55 : Triple := ⟨r164,r165,r166,by decide⟩
private def catalog : Array Triple := #[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55]
private def pick (n : Nat) : Triple := catalog[n]?.getD t0
private def line0 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check0 : ∀ c : Fin 27, !hard 0 c.val || covers (pick ((line0)[c.val]?.getD 0)) 0 c.val := by decide
private def line1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check1 : ∀ c : Fin 27, !hard 1 c.val || covers (pick ((line1)[c.val]?.getD 0)) 1 c.val := by decide
private def line2 : Array Nat := #[1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1]
private theorem check2 : ∀ c : Fin 27, !hard 2 c.val || covers (pick ((line2)[c.val]?.getD 0)) 2 c.val := by decide
private def line3 : Array Nat := #[3,0,4,5,0,4,6,0,4,7,0,3,8,0,4,9,0,4,10,0,4,11,0,4,12,0,4]
private theorem check3 : ∀ c : Fin 27, !hard 3 c.val || covers (pick ((line3)[c.val]?.getD 0)) 3 c.val := by decide
private def line4 : Array Nat := #[0,0,13,0,0,13,0,0,14,0,0,13,0,0,13,0,0,14,0,0,13,0,0,13,0,0,14]
private theorem check4 : ∀ c : Fin 27, !hard 4 c.val || covers (pick ((line4)[c.val]?.getD 0)) 4 c.val := by decide
private def line5 : Array Nat := #[0,15,0,0,16,0,0,15,0,0,15,0,0,16,0,0,15,0,0,15,0,0,16,0,0,15,0]
private theorem check5 : ∀ c : Fin 27, !hard 5 c.val || covers (pick ((line5)[c.val]?.getD 0)) 5 c.val := by decide
private def line6 : Array Nat := #[17,3,0,18,3,0,4,3,0,19,3,0,20,3,0,21,3,0,22,3,0,23,3,0,24,3,0]
private theorem check6 : ∀ c : Fin 27, !hard 6 c.val || covers (pick ((line6)[c.val]?.getD 0)) 6 c.val := by decide
private def line7 : Array Nat := #[13,13,25,13,13,26,13,13,27,13,13,25,13,13,26,13,13,27,13,13,25,13,13,26,13,13,27]
private theorem check7 : ∀ c : Fin 27, !hard 7 c.val || covers (pick ((line7)[c.val]?.getD 0)) 7 c.val := by decide
private def line8 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check8 : ∀ c : Fin 27, !hard 8 c.val || covers (pick ((line8)[c.val]?.getD 0)) 8 c.val := by decide
private def line9 : Array Nat := #[3,4,3,3,3,3,3,3,3,3,4,3,3,3,3,3,3,3,3,4,3,3,3,3,3,3,3]
private theorem check9 : ∀ c : Fin 27, !hard 9 c.val || covers (pick ((line9)[c.val]?.getD 0)) 9 c.val := by decide
private def line10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check10 : ∀ c : Fin 27, !hard 10 c.val || covers (pick ((line10)[c.val]?.getD 0)) 10 c.val := by decide
private def line11 : Array Nat := #[1,28,1,1,29,1,1,30,1,1,28,1,1,29,1,1,30,1,1,28,1,1,29,1,1,30,1]
private theorem check11 : ∀ c : Fin 27, !hard 11 c.val || covers (pick ((line11)[c.val]?.getD 0)) 11 c.val := by decide
private def line12 : Array Nat := #[9,0,4,10,0,4,11,0,4,12,0,4,3,0,4,5,0,4,6,0,4,7,0,4,8,0,3]
private theorem check12 : ∀ c : Fin 27, !hard 12 c.val || covers (pick ((line12)[c.val]?.getD 0)) 12 c.val := by decide
private def line13 : Array Nat := #[0,0,31,0,0,31,0,0,32,0,0,31,0,0,31,0,0,32,0,0,31,0,0,31,0,0,32]
private theorem check13 : ∀ c : Fin 27, !hard 13 c.val || covers (pick ((line13)[c.val]?.getD 0)) 13 c.val := by decide
private def line14 : Array Nat := #[0,33,0,0,34,0,0,34,0,0,33,0,0,34,0,0,34,0,0,33,0,0,34,0,0,34,0]
private theorem check14 : ∀ c : Fin 27, !hard 14 c.val || covers (pick ((line14)[c.val]?.getD 0)) 14 c.val := by decide
private def line15 : Array Nat := #[24,3,0,22,3,0,20,3,0,4,3,0,17,3,0,23,3,0,21,3,0,19,3,0,18,3,0]
private theorem check15 : ∀ c : Fin 27, !hard 15 c.val || covers (pick ((line15)[c.val]?.getD 0)) 15 c.val := by decide
private def line16 : Array Nat := #[13,13,35,13,13,35,13,13,35,13,13,35,13,13,35,13,13,35,13,13,35,13,13,35,13,13,35]
private theorem check16 : ∀ c : Fin 27, !hard 16 c.val || covers (pick ((line16)[c.val]?.getD 0)) 16 c.val := by decide
private def line17 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check17 : ∀ c : Fin 27, !hard 17 c.val || covers (pick ((line17)[c.val]?.getD 0)) 17 c.val := by decide
private def line18 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check18 : ∀ c : Fin 27, !hard 18 c.val || covers (pick ((line18)[c.val]?.getD 0)) 18 c.val := by decide
private def line19 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check19 : ∀ c : Fin 27, !hard 19 c.val || covers (pick ((line19)[c.val]?.getD 0)) 19 c.val := by decide
private def line20 : Array Nat := #[1,36,1,1,37,1,1,38,1,1,36,1,1,37,1,1,38,1,1,36,1,1,37,1,1,38,1]
private theorem check20 : ∀ c : Fin 27, !hard 20 c.val || covers (pick ((line20)[c.val]?.getD 0)) 20 c.val := by decide
private def line21 : Array Nat := #[11,0,4,12,0,3,3,0,4,5,0,4,6,0,4,7,0,4,8,0,4,9,0,4,10,0,4]
private theorem check21 : ∀ c : Fin 27, !hard 21 c.val || covers (pick ((line21)[c.val]?.getD 0)) 21 c.val := by decide
private def line22 : Array Nat := #[0,0,39,0,0,40,0,0,39,0,0,39,0,0,40,0,0,39,0,0,39,0,0,40,0,0,39]
private theorem check22 : ∀ c : Fin 27, !hard 22 c.val || covers (pick ((line22)[c.val]?.getD 0)) 22 c.val := by decide
private def line23 : Array Nat := #[0,41,0,0,42,0,0,41,0,0,41,0,0,42,0,0,41,0,0,41,0,0,42,0,0,41,0]
private theorem check23 : ∀ c : Fin 27, !hard 23 c.val || covers (pick ((line23)[c.val]?.getD 0)) 23 c.val := by decide
private def line24 : Array Nat := #[23,3,0,4,3,0,22,3,0,18,3,0,21,3,0,17,3,0,20,3,0,24,3,0,19,3,0]
private theorem check24 : ∀ c : Fin 27, !hard 24 c.val || covers (pick ((line24)[c.val]?.getD 0)) 24 c.val := by decide
private def line25 : Array Nat := #[13,13,43,13,13,44,13,13,45,13,13,43,13,13,44,13,13,45,13,13,43,13,13,44,13,13,45]
private theorem check25 : ∀ c : Fin 27, !hard 25 c.val || covers (pick ((line25)[c.val]?.getD 0)) 25 c.val := by decide
private def line26 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1]
private theorem check26 : ∀ c : Fin 27, !hard 26 c.val || covers (pick ((line26)[c.val]?.getD 0)) 26 c.val := by decide
private def line27 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check27 : ∀ c : Fin 27, !hard 27 c.val || covers (pick ((line27)[c.val]?.getD 0)) 27 c.val := by decide
private def line28 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check28 : ∀ c : Fin 27, !hard 28 c.val || covers (pick ((line28)[c.val]?.getD 0)) 28 c.val := by decide
private def line29 : Array Nat := #[1,46,1,1,46,1,1,46,1,1,46,1,1,46,1,1,46,1,1,46,1,1,46,1,1,46,1]
private theorem check29 : ∀ c : Fin 27, !hard 29 c.val || covers (pick ((line29)[c.val]?.getD 0)) 29 c.val := by decide
private def line30 : Array Nat := #[10,0,3,11,0,4,12,0,4,3,0,4,5,0,4,6,0,4,7,0,4,8,0,4,9,0,4]
private theorem check30 : ∀ c : Fin 27, !hard 30 c.val || covers (pick ((line30)[c.val]?.getD 0)) 30 c.val := by decide
private def line31 : Array Nat := #[0,0,47,0,0,47,0,0,13,0,0,47,0,0,47,0,0,13,0,0,47,0,0,47,0,0,13]
private theorem check31 : ∀ c : Fin 27, !hard 31 c.val || covers (pick ((line31)[c.val]?.getD 0)) 31 c.val := by decide
private def line32 : Array Nat := #[0,16,0,0,48,0,0,16,0,0,16,0,0,48,0,0,16,0,0,16,0,0,48,0,0,16,0]
private theorem check32 : ∀ c : Fin 27, !hard 32 c.val || covers (pick ((line32)[c.val]?.getD 0)) 32 c.val := by decide
private def line33 : Array Nat := #[22,3,0,23,3,0,24,3,0,17,3,0,18,3,0,4,3,0,19,3,0,20,3,0,21,3,0]
private theorem check33 : ∀ c : Fin 27, !hard 33 c.val || covers (pick ((line33)[c.val]?.getD 0)) 33 c.val := by decide
private def line34 : Array Nat := #[13,13,26,13,13,27,13,13,25,13,13,26,13,13,27,13,13,25,13,13,26,13,13,27,13,13,25]
private theorem check34 : ∀ c : Fin 27, !hard 34 c.val || covers (pick ((line34)[c.val]?.getD 0)) 34 c.val := by decide
private def line35 : Array Nat := #[2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check35 : ∀ c : Fin 27, !hard 35 c.val || covers (pick ((line35)[c.val]?.getD 0)) 35 c.val := by decide
private def line36 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check36 : ∀ c : Fin 27, !hard 36 c.val || covers (pick ((line36)[c.val]?.getD 0)) 36 c.val := by decide
private def line37 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check37 : ∀ c : Fin 27, !hard 37 c.val || covers (pick ((line37)[c.val]?.getD 0)) 37 c.val := by decide
private def line38 : Array Nat := #[1,29,1,1,30,1,1,28,1,1,29,1,1,30,1,1,28,1,1,29,1,1,30,1,1,28,1]
private theorem check38 : ∀ c : Fin 27, !hard 38 c.val || covers (pick ((line38)[c.val]?.getD 0)) 38 c.val := by decide
private def line39 : Array Nat := #[6,0,4,7,0,4,8,0,4,9,0,4,10,0,4,11,0,3,12,0,4,3,0,4,5,0,4]
private theorem check39 : ∀ c : Fin 27, !hard 39 c.val || covers (pick ((line39)[c.val]?.getD 0)) 39 c.val := by decide
private def line40 : Array Nat := #[0,0,49,0,0,49,0,0,31,0,0,49,0,0,49,0,0,31,0,0,49,0,0,49,0,0,31]
private theorem check40 : ∀ c : Fin 27, !hard 40 c.val || covers (pick ((line40)[c.val]?.getD 0)) 40 c.val := by decide
private def line41 : Array Nat := #[0,50,0,0,33,0,0,33,0,0,50,0,0,33,0,0,33,0,0,50,0,0,33,0,0,33,0]
private theorem check41 : ∀ c : Fin 27, !hard 41 c.val || covers (pick ((line41)[c.val]?.getD 0)) 41 c.val := by decide
private def line42 : Array Nat := #[21,3,0,19,3,0,18,3,0,24,3,0,22,3,0,20,3,0,4,3,0,17,3,0,23,3,0]
private theorem check42 : ∀ c : Fin 27, !hard 42 c.val || covers (pick ((line42)[c.val]?.getD 0)) 42 c.val := by decide
private def line43 : Array Nat := #[13,13,51,13,13,51,13,13,51,13,13,51,13,13,51,13,13,51,13,13,51,13,13,51,13,13,51]
private theorem check43 : ∀ c : Fin 27, !hard 43 c.val || covers (pick ((line43)[c.val]?.getD 0)) 43 c.val := by decide
private def line44 : Array Nat := #[2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check44 : ∀ c : Fin 27, !hard 44 c.val || covers (pick ((line44)[c.val]?.getD 0)) 44 c.val := by decide
private def line45 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check45 : ∀ c : Fin 27, !hard 45 c.val || covers (pick ((line45)[c.val]?.getD 0)) 45 c.val := by decide
private def line46 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check46 : ∀ c : Fin 27, !hard 46 c.val || covers (pick ((line46)[c.val]?.getD 0)) 46 c.val := by decide
private def line47 : Array Nat := #[1,37,1,1,38,1,1,36,1,1,37,1,1,38,1,1,36,1,1,37,1,1,38,1,1,36,1]
private theorem check47 : ∀ c : Fin 27, !hard 47 c.val || covers (pick ((line47)[c.val]?.getD 0)) 47 c.val := by decide
private def line48 : Array Nat := #[8,0,4,9,0,4,10,0,4,11,0,4,12,0,4,3,0,4,5,0,4,6,0,3,7,0,4]
private theorem check48 : ∀ c : Fin 27, !hard 48 c.val || covers (pick ((line48)[c.val]?.getD 0)) 48 c.val := by decide
private def line49 : Array Nat := #[0,0,52,0,0,39,0,0,52,0,0,52,0,0,39,0,0,52,0,0,52,0,0,39,0,0,52]
private theorem check49 : ∀ c : Fin 27, !hard 49 c.val || covers (pick ((line49)[c.val]?.getD 0)) 49 c.val := by decide
private def line50 : Array Nat := #[0,42,0,0,53,0,0,42,0,0,42,0,0,53,0,0,42,0,0,42,0,0,53,0,0,42,0]
private theorem check50 : ∀ c : Fin 27, !hard 50 c.val || covers (pick ((line50)[c.val]?.getD 0)) 50 c.val := by decide
private def line51 : Array Nat := #[20,3,0,24,3,0,19,3,0,23,3,0,4,3,0,22,3,0,18,3,0,21,3,0,17,3,0]
private theorem check51 : ∀ c : Fin 27, !hard 51 c.val || covers (pick ((line51)[c.val]?.getD 0)) 51 c.val := by decide
private def line52 : Array Nat := #[13,13,45,13,13,43,13,13,44,13,13,45,13,13,43,13,13,44,13,13,45,13,13,43,13,13,44]
private theorem check52 : ∀ c : Fin 27, !hard 52 c.val || covers (pick ((line52)[c.val]?.getD 0)) 52 c.val := by decide
private def line53 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2]
private theorem check53 : ∀ c : Fin 27, !hard 53 c.val || covers (pick ((line53)[c.val]?.getD 0)) 53 c.val := by decide
private def line54 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check54 : ∀ c : Fin 27, !hard 54 c.val || covers (pick ((line54)[c.val]?.getD 0)) 54 c.val := by decide
private def line55 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check55 : ∀ c : Fin 27, !hard 55 c.val || covers (pick ((line55)[c.val]?.getD 0)) 55 c.val := by decide
private def line56 : Array Nat := #[1,54,1,1,54,1,1,54,1,1,54,1,1,54,1,1,54,1,1,54,1,1,54,1,1,54,1]
private theorem check56 : ∀ c : Fin 27, !hard 56 c.val || covers (pick ((line56)[c.val]?.getD 0)) 56 c.val := by decide
private def line57 : Array Nat := #[7,0,4,8,0,4,9,0,4,10,0,4,11,0,4,12,0,4,3,0,3,5,0,4,6,0,4]
private theorem check57 : ∀ c : Fin 27, !hard 57 c.val || covers (pick ((line57)[c.val]?.getD 0)) 57 c.val := by decide
private def line58 : Array Nat := #[0,0,14,0,0,14,0,0,47,0,0,14,0,0,14,0,0,47,0,0,14,0,0,14,0,0,47]
private theorem check58 : ∀ c : Fin 27, !hard 58 c.val || covers (pick ((line58)[c.val]?.getD 0)) 58 c.val := by decide
private def line59 : Array Nat := #[0,48,0,0,15,0,0,48,0,0,48,0,0,15,0,0,48,0,0,48,0,0,15,0,0,48,0]
private theorem check59 : ∀ c : Fin 27, !hard 59 c.val || covers (pick ((line59)[c.val]?.getD 0)) 59 c.val := by decide
private def line60 : Array Nat := #[19,3,0,20,3,0,21,3,0,22,3,0,23,3,0,24,3,0,17,3,0,18,3,0,4,3,0]
private theorem check60 : ∀ c : Fin 27, !hard 60 c.val || covers (pick ((line60)[c.val]?.getD 0)) 60 c.val := by decide
private def line61 : Array Nat := #[0,13,27,0,13,25,0,13,26,0,13,27,0,13,25,0,13,26,0,13,27,0,13,25,0,13,26]
private theorem check61 : ∀ c : Fin 27, !hard 61 c.val || covers (pick ((line61)[c.val]?.getD 0)) 61 c.val := by decide
private def line62 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2]
private theorem check62 : ∀ c : Fin 27, !hard 62 c.val || covers (pick ((line62)[c.val]?.getD 0)) 62 c.val := by decide
private def line63 : Array Nat := #[3,3,3,3,4,3,3,4,3,3,3,3,3,4,3,3,4,3,3,3,3,3,4,3,3,4,3]
private theorem check63 : ∀ c : Fin 27, !hard 63 c.val || covers (pick ((line63)[c.val]?.getD 0)) 63 c.val := by decide
private def line64 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check64 : ∀ c : Fin 27, !hard 64 c.val || covers (pick ((line64)[c.val]?.getD 0)) 64 c.val := by decide
private def line65 : Array Nat := #[1,30,1,1,28,1,1,29,1,1,30,1,1,28,1,1,29,1,1,30,1,1,28,1,1,29,1]
private theorem check65 : ∀ c : Fin 27, !hard 65 c.val || covers (pick ((line65)[c.val]?.getD 0)) 65 c.val := by decide
private def line66 : Array Nat := #[12,0,4,3,0,4,5,0,3,6,0,4,7,0,4,8,0,4,9,0,4,10,0,4,11,0,4]
private theorem check66 : ∀ c : Fin 27, !hard 66 c.val || covers (pick ((line66)[c.val]?.getD 0)) 66 c.val := by decide
private def line67 : Array Nat := #[0,0,32,0,0,32,0,0,49,0,0,32,0,0,32,0,0,49,0,0,32,0,0,32,0,0,49]
private theorem check67 : ∀ c : Fin 27, !hard 67 c.val || covers (pick ((line67)[c.val]?.getD 0)) 67 c.val := by decide
private def line68 : Array Nat := #[0,34,0,0,50,0,0,50,0,0,34,0,0,50,0,0,50,0,0,34,0,0,50,0,0,50,0]
private theorem check68 : ∀ c : Fin 27, !hard 68 c.val || covers (pick ((line68)[c.val]?.getD 0)) 68 c.val := by decide
private def line69 : Array Nat := #[4,3,0,17,3,0,23,3,0,21,3,0,19,3,0,18,3,0,24,3,0,22,3,0,20,3,0]
private theorem check69 : ∀ c : Fin 27, !hard 69 c.val || covers (pick ((line69)[c.val]?.getD 0)) 69 c.val := by decide
private def line70 : Array Nat := #[13,13,55,13,13,55,13,13,55,13,13,55,13,13,55,13,13,55,13,13,55,13,13,55,13,13,55]
private theorem check70 : ∀ c : Fin 27, !hard 70 c.val || covers (pick ((line70)[c.val]?.getD 0)) 70 c.val := by decide
private def line71 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2]
private theorem check71 : ∀ c : Fin 27, !hard 71 c.val || covers (pick ((line71)[c.val]?.getD 0)) 71 c.val := by decide
private def line72 : Array Nat := #[3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3,3,4,3]
private theorem check72 : ∀ c : Fin 27, !hard 72 c.val || covers (pick ((line72)[c.val]?.getD 0)) 72 c.val := by decide
private def line73 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check73 : ∀ c : Fin 27, !hard 73 c.val || covers (pick ((line73)[c.val]?.getD 0)) 73 c.val := by decide
private def line74 : Array Nat := #[1,38,1,1,36,1,1,37,1,1,38,1,1,36,1,1,37,1,1,38,1,1,36,1,1,37,1]
private theorem check74 : ∀ c : Fin 27, !hard 74 c.val || covers (pick ((line74)[c.val]?.getD 0)) 74 c.val := by decide
private def line75 : Array Nat := #[5,0,4,6,0,4,7,0,4,8,0,4,9,0,3,10,0,4,11,0,4,12,0,4,3,0,4]
private theorem check75 : ∀ c : Fin 27, !hard 75 c.val || covers (pick ((line75)[c.val]?.getD 0)) 75 c.val := by decide
private def line76 : Array Nat := #[0,0,40,0,0,52,0,0,40,0,0,40,0,0,52,0,0,40,0,0,40,0,0,52,0,0,40]
private theorem check76 : ∀ c : Fin 27, !hard 76 c.val || covers (pick ((line76)[c.val]?.getD 0)) 76 c.val := by decide
private def line77 : Array Nat := #[0,53,0,0,41,0,0,53,0,0,53,0,0,41,0,0,53,0,0,53,0,0,41,0,0,53,0]
private theorem check77 : ∀ c : Fin 27, !hard 77 c.val || covers (pick ((line77)[c.val]?.getD 0)) 77 c.val := by decide
private def line78 : Array Nat := #[18,3,0,21,3,0,17,3,0,20,3,0,24,3,0,19,3,0,23,3,0,4,3,0,22,3,0]
private theorem check78 : ∀ c : Fin 27, !hard 78 c.val || covers (pick ((line78)[c.val]?.getD 0)) 78 c.val := by decide
private def line79 : Array Nat := #[13,13,44,13,13,45,13,13,43,13,13,44,13,13,45,13,13,43,13,13,44,13,13,45,13,13,43]
private theorem check79 : ∀ c : Fin 27, !hard 79 c.val || covers (pick ((line79)[c.val]?.getD 0)) 79 c.val := by decide
private def line80 : Array Nat := #[2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check80 : ∀ c : Fin 27, !hard 80 c.val || covers (pick ((line80)[c.val]?.getD 0)) 80 c.val := by decide
theorem uniform (b : Fin 81) (c : Fin 27) (h : hard b.val c.val) :
    ∃ D : Triple, covers D b.val c.val := by
  have one (i : ℕ) (D : Triple) (ok : (!hard i c.val || covers D i c.val) = true)
      (h : hard i c.val = true) : ∃ T : Triple, covers T i c.val := by
    exact ⟨D,by simpa [h] using ok⟩
  fin_cases b
  · exact one 0 _ (check0 c) h
  · exact one 1 _ (check1 c) h
  · exact one 2 _ (check2 c) h
  · exact one 3 _ (check3 c) h
  · exact one 4 _ (check4 c) h
  · exact one 5 _ (check5 c) h
  · exact one 6 _ (check6 c) h
  · exact one 7 _ (check7 c) h
  · exact one 8 _ (check8 c) h
  · exact one 9 _ (check9 c) h
  · exact one 10 _ (check10 c) h
  · exact one 11 _ (check11 c) h
  · exact one 12 _ (check12 c) h
  · exact one 13 _ (check13 c) h
  · exact one 14 _ (check14 c) h
  · exact one 15 _ (check15 c) h
  · exact one 16 _ (check16 c) h
  · exact one 17 _ (check17 c) h
  · exact one 18 _ (check18 c) h
  · exact one 19 _ (check19 c) h
  · exact one 20 _ (check20 c) h
  · exact one 21 _ (check21 c) h
  · exact one 22 _ (check22 c) h
  · exact one 23 _ (check23 c) h
  · exact one 24 _ (check24 c) h
  · exact one 25 _ (check25 c) h
  · exact one 26 _ (check26 c) h
  · exact one 27 _ (check27 c) h
  · exact one 28 _ (check28 c) h
  · exact one 29 _ (check29 c) h
  · exact one 30 _ (check30 c) h
  · exact one 31 _ (check31 c) h
  · exact one 32 _ (check32 c) h
  · exact one 33 _ (check33 c) h
  · exact one 34 _ (check34 c) h
  · exact one 35 _ (check35 c) h
  · exact one 36 _ (check36 c) h
  · exact one 37 _ (check37 c) h
  · exact one 38 _ (check38 c) h
  · exact one 39 _ (check39 c) h
  · exact one 40 _ (check40 c) h
  · exact one 41 _ (check41 c) h
  · exact one 42 _ (check42 c) h
  · exact one 43 _ (check43 c) h
  · exact one 44 _ (check44 c) h
  · exact one 45 _ (check45 c) h
  · exact one 46 _ (check46 c) h
  · exact one 47 _ (check47 c) h
  · exact one 48 _ (check48 c) h
  · exact one 49 _ (check49 c) h
  · exact one 50 _ (check50 c) h
  · exact one 51 _ (check51 c) h
  · exact one 52 _ (check52 c) h
  · exact one 53 _ (check53 c) h
  · exact one 54 _ (check54 c) h
  · exact one 55 _ (check55 c) h
  · exact one 56 _ (check56 c) h
  · exact one 57 _ (check57 c) h
  · exact one 58 _ (check58 c) h
  · exact one 59 _ (check59 c) h
  · exact one 60 _ (check60 c) h
  · exact one 61 _ (check61 c) h
  · exact one 62 _ (check62 c) h
  · exact one 63 _ (check63 c) h
  · exact one 64 _ (check64 c) h
  · exact one 65 _ (check65 c) h
  · exact one 66 _ (check66 c) h
  · exact one 67 _ (check67 c) h
  · exact one 68 _ (check68 c) h
  · exact one 69 _ (check69 c) h
  · exact one 70 _ (check70 c) h
  · exact one 71 _ (check71 c) h
  · exact one 72 _ (check72 c) h
  · exact one 73 _ (check73 c) h
  · exact one 74 _ (check74 c) h
  · exact one 75 _ (check75 c) h
  · exact one 76 _ (check76 c) h
  · exact one 77 _ (check77 c) h
  · exact one 78 _ (check78 c) h
  · exact one 79 _ (check79 c) h
  · exact one 80 _ (check80 c) h
#print axioms uniform
end ThreeCubesResearch.InteriorDirectionKernel
