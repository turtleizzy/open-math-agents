import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic

/-! Kernel-checked finite arithmetic data for the 1,000-to-one prime-direction
catalog. The rows and certificates are integral. No native decision procedure
is used. -/
namespace ThreeCubesResearch.HighPrimeDirectionKernel
set_option maxRecDepth 25000
set_option maxHeartbeats 10000000

structure Row where
  q : ℕ
  u : ℤ
  h : ℤ
  prime : q.Prime
  large : 1000000 < q
  primitive : u % 3 ≠ 0
  sum : u^3+(3-u)^3+(3*h)^3=9*(q:ℤ)
  height : 1000*(q:ℤ) ≤ max (abs u) (max (abs (3-u)) (abs (3*h)))

def ht (v : Row) : ℤ := max (abs v.u) (max (abs (3-v.u)) (abs (3*v.h)))

structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ

def dot (a b : Vec) : ℤ := a.x*b.x+a.y*b.y+a.z*b.z

def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

def squares (v : Row) : Vec := ⟨v.u^2,(3-v.u)^2,(3*v.h)^2⟩

def arch (a b c : Row) : Prop :=
  let A := squares a
  let B := squares b
  let C := squares c
  let U := cross B C
  let V := cross C A
  let W := cross A B
  36*((ht a)^2*dot U U + (ht b)^2*dot V V + (ht c)^2*dot W W) <
    1000*(dot A U)^2

instance (a b c : Row) : Decidable (arch a b c) := by unfold arch; infer_instance

structure Triple where
  a : Row
  b : Row
  c : Row
  real_bound : arch a b c

def test (v : Row) (b c : ℕ) : Bool :=
  let u := v.u%243
  let h := v.h%243
  let B : ℤ := b
  let C : ℤ := c
  let m := 2*u-3+3*B*(u-3)^2+9*C*h^2
  let s := (1-9*B)^2+3*B*(2-9*B)*u+9*C^2*h
  let D := m^2 - 4*((v.q:ℤ)%243)*s
  D%3==1 || D%27==9 || D%243==81

def hard (b c : ℕ) : Bool :=
  let n := (b+c^3)%9
  n==2 || n==3 || n==6 || n==7

def covers (D : Triple) (b c : ℕ) : Bool :=
  test D.a b c && test D.b b c && test D.c b c

private def r0 : Row := ⟨55950001,(-88881143374),(-13809120),by norm_num,by decide,by decide,by decide,by decide⟩
private def r1 : Row := ⟨54349423,64265114807,(-11124396),by norm_num,by decide,by decide,by decide,by decide⟩
private def r2 : Row := ⟨15750907,46532346848,(-8970078),by norm_num,by decide,by decide,by decide,by decide⟩
private def r3 : Row := ⟨28499929,(-77018037286),(-12551276),by norm_num,by decide,by decide,by decide,by decide⟩
private def r4 : Row := ⟨3953149,(-6225675322),(-2346482),by norm_num,by decide,by decide,by decide,by decide⟩
private def r5 : Row := ⟨17093221,(-65563875067),(-11273774),by norm_num,by decide,by decide,by decide,by decide⟩
private def r6 : Row := ⟨4419673,(-91619937815),(-14091360),by norm_num,by decide,by decide,by decide,by decide⟩
private def r7 : Row := ⟨12671719,31218584287,(-6874404),by norm_num,by decide,by decide,by decide,by decide⟩
private def r8 : Row := ⟨12219829,37213779622,(-7728504),by norm_num,by decide,by decide,by decide,by decide⟩
private def r9 : Row := ⟨6166483,(-25271068037),(-5970930),by norm_num,by decide,by decide,by decide,by decide⟩
private def r10 : Row := ⟨32787493,(-34775469779),(-7387116),by norm_num,by decide,by decide,by decide,by decide⟩
private def r11 : Row := ⟨1051549,47646556942,(-9112704),by norm_num,by decide,by decide,by decide,by decide⟩
private def r12 : Row := ⟨12602743,(-30205705649),(-6724896),by norm_num,by decide,by decide,by decide,by decide⟩
private def r13 : Row := ⟨58037899,87911871955,(-13708542),by norm_num,by decide,by decide,by decide,by decide⟩
private def r14 : Row := ⟨3738607,60697797700,(-10708818),by norm_num,by decide,by decide,by decide,by decide⟩
private def r15 : Row := ⟨28861993,(-55879273046),(-10134292),by norm_num,by decide,by decide,by decide,by decide⟩
private def r16 : Row := ⟨7104961,(-46386835391),(-8951368),by norm_num,by decide,by decide,by decide,by decide⟩
private def r17 : Row := ⟨36457957,98874884158,(-14825758),by norm_num,by decide,by decide,by decide,by decide⟩
private def r18 : Row := ⟨3520261,5525281454,(-2167018),by norm_num,by decide,by decide,by decide,by decide⟩
private def r19 : Row := ⟨3253711,(-21743154388),(-5401420),by norm_num,by decide,by decide,by decide,by decide⟩
private def r20 : Row := ⟨6487519,(-6731726689),(-2471974),by norm_num,by decide,by decide,by decide,by decide⟩
private def r21 : Row := ⟨13037767,(-16621586945),(-4515868),by norm_num,by decide,by decide,by decide,by decide⟩
private def r22 : Row := ⟨5905483,95343415507,(-14470606),by norm_num,by decide,by decide,by decide,by decide⟩
private def r23 : Row := ⟨16373689,86053302586,(-13514644),by norm_num,by decide,by decide,by decide,by decide⟩
private def r24 : Row := ⟨14009731,63248792707,(-11006800),by norm_num,by decide,by decide,by decide,by decide⟩
private def r25 : Row := ⟨45325699,(-66531468005),(-11384422),by norm_num,by decide,by decide,by decide,by decide⟩
private def r26 : Row := ⟨35354113,(-60450590726),(-10679722),by norm_num,by decide,by decide,by decide,by decide⟩
private def r27 : Row := ⟨9596023,(-21185644265),(-5308690),by norm_num,by decide,by decide,by decide,by decide⟩
private def r28 : Row := ⟨41810299,68115166147,(-11564374),by norm_num,by decide,by decide,by decide,by decide⟩
private def r29 : Row := ⟨3836977,80339831497,(-12909622),by norm_num,by decide,by decide,by decide,by decide⟩
private def r30 : Row := ⟨1558483,(-8987357960),(-2997190),by norm_num,by decide,by decide,by decide,by decide⟩
private def r31 : Row := ⟨6192583,30719560663,(-6800950),by norm_num,by decide,by decide,by decide,by decide⟩
private def r32 : Row := ⟨9214729,17847921745,(-4735342),by norm_num,by decide,by decide,by decide,by decide⟩
private def r33 : Row := ⟨38131657,(-41550071111),(-8317780),by norm_num,by decide,by decide,by decide,by decide⟩
private def r34 : Row := ⟨13131583,(-21616656785),(-5380450),by norm_num,by decide,by decide,by decide,by decide⟩
private def r35 : Row := ⟨6728713,(-8389274102),(-2862700),by norm_num,by decide,by decide,by decide,by decide⟩
private def r36 : Row := ⟨7033501,8425803445,(-2871004),by norm_num,by decide,by decide,by decide,by decide⟩
private def r37 : Row := ⟨65486899,73471481179,(-12162946),by norm_num,by decide,by decide,by decide,by decide⟩
private def r38 : Row := ⟨28275463,(-53986902977),(-9904180),by norm_num,by decide,by decide,by decide,by decide⟩
private def r39 : Row := ⟨27788407,(-59419304036),(-10557910),by norm_num,by decide,by decide,by decide,by decide⟩
private def r40 : Row := ⟨77213329,82038361033,(-13090942),by norm_num,by decide,by decide,by decide,by decide⟩
private def r41 : Row := ⟨46466269,(-47767765067),(-9128152),by norm_num,by decide,by decide,by decide,by decide⟩
private def r42 : Row := ⟨49197319,55602693892,(-10100824),by norm_num,by decide,by decide,by decide,by decide⟩
private def r43 : Row := ⟨5673373,(-12389496371),(-3712462),by norm_num,by decide,by decide,by decide,by decide⟩
private def r44 : Row := ⟨5758099,22355401384,(-5502346),by norm_num,by decide,by decide,by decide,by decide⟩
private def r45 : Row := ⟨10809307,(-88869056072),(-13807868),by norm_num,by decide,by decide,by decide,by decide⟩
private def r46 : Row := ⟨2655469,27019995493,(-6243332),by norm_num,by decide,by decide,by decide,by decide⟩
private def r47 : Row := ⟨2464669,(-5292870386),(-2105816),by norm_num,by decide,by decide,by decide,by decide⟩
private def r48 : Row := ⟨2273833,3883941913,(-1713200),by norm_num,by decide,by decide,by decide,by decide⟩
private def r49 : Row := ⟨26388217,(-39167676599),(-7996712),by norm_num,by decide,by decide,by decide,by decide⟩
private def r50 : Row := ⟨9515269,13811307574,(-3991316),by norm_num,by decide,by decide,by decide,by decide⟩
private def r51 : Row := ⟨1705849,1747954490,(-1006112),by norm_num,by decide,by decide,by decide,by decide⟩
private def r52 : Row := ⟨12734629,25996218341,(-6084614),by norm_num,by decide,by decide,by decide,by decide⟩
private def r53 : Row := ⟨7046107,(-22088953165),(-5458538),by norm_num,by decide,by decide,by decide,by decide⟩
private def r54 : Row := ⟨11311801,14480063177,(-4119140),by norm_num,by decide,by decide,by decide,by decide⟩
private def r55 : Row := ⟨6013753,(-24434672863),(-5838446),by norm_num,by decide,by decide,by decide,by decide⟩
private def r56 : Row := ⟨2383567,13289330903,(-3890108),by norm_num,by decide,by decide,by decide,by decide⟩
private def r57 : Row := ⟨6497683,(-78995410189),(-12765196),by norm_num,by decide,by decide,by decide,by decide⟩
private def r58 : Row := ⟨11688631,(-71510326729),(-11945530),by norm_num,by decide,by decide,by decide,by decide⟩
private def r59 : Row := ⟨18295477,96560847965,(-14593528),by norm_num,by decide,by decide,by decide,by decide⟩
private def r60 : Row := ⟨3836977,(-80339831494),(-12909622),by norm_num,by decide,by decide,by decide,by decide⟩
private def r61 : Row := ⟨9596023,21185644268,(-5308690),by norm_num,by decide,by decide,by decide,by decide⟩
private def r62 : Row := ⟨11524561,16819909274,(-4551718),by norm_num,by decide,by decide,by decide,by decide⟩
private def r63 : Row := ⟨3475453,9997613981,(-3217786),by norm_num,by decide,by decide,by decide,by decide⟩
private def r64 : Row := ⟨1451713,(-1694185471),(-985372),by norm_num,by decide,by decide,by decide,by decide⟩
private def r65 : Row := ⟨72891211,(-75447610237),(-12380074),by norm_num,by decide,by decide,by decide,by decide⟩
private def r66 : Row := ⟨15961129,21646349849,(-5385376),by norm_num,by decide,by decide,by decide,by decide⟩
private def r67 : Row := ⟨5905483,(-95343415504),(-14470606),by norm_num,by decide,by decide,by decide,by decide⟩
private def r68 : Row := ⟨10554757,11463660974,(-3525130),by norm_num,by decide,by decide,by decide,by decide⟩
private def r69 : Row := ⟨1666447,(-73201559452),(-12133138),by norm_num,by decide,by decide,by decide,by decide⟩
private def r70 : Row := ⟨28192597,28395225470,(-6453418),by norm_num,by decide,by decide,by decide,by decide⟩
private def r71 : Row := ⟨2689243,11143690256,(-3459226),by norm_num,by decide,by decide,by decide,by decide⟩
private def r72 : Row := ⟨28281157,(-37488637258),(-7766512),by norm_num,by decide,by decide,by decide,by decide⟩
private def r73 : Row := ⟨5758099,(-22355401381),(-5502346),by norm_num,by decide,by decide,by decide,by decide⟩
private def r74 : Row := ⟨5673373,12389496374,(-3712462),by norm_num,by decide,by decide,by decide,by decide⟩
private def r75 : Row := ⟨20040289,32772863738,(-7100722),by norm_num,by decide,by decide,by decide,by decide⟩
private def r76 : Row := ⟨56204503,94097665559,(-14344282),by norm_num,by decide,by decide,by decide,by decide⟩
private def r77 : Row := ⟨12282163,(-18956426704),(-4929436),by norm_num,by decide,by decide,by decide,by decide⟩
private def r78 : Row := ⟨6018127,(-20163309649),(-5136502),by norm_num,by decide,by decide,by decide,by decide⟩
private def r79 : Row := ⟨3546241,(-5135031358),(-2063740),by norm_num,by decide,by decide,by decide,by decide⟩
private def r80 : Row := ⟨23631199,36703225892,(-7657654),by norm_num,by decide,by decide,by decide,by decide⟩
private def r81 : Row := ⟨6728713,8389274105,(-2862700),by norm_num,by decide,by decide,by decide,by decide⟩
private def r82 : Row := ⟨38131657,41550071114,(-8317780),by norm_num,by decide,by decide,by decide,by decide⟩
private def r83 : Row := ⟨13131583,21616656788,(-5380450),by norm_num,by decide,by decide,by decide,by decide⟩
private def r84 : Row := ⟨2762281,(-7410250879),(-2635410),by norm_num,by decide,by decide,by decide,by decide⟩
private def r85 : Row := ⟨11248507,48857993624,(-9266520),by norm_num,by decide,by decide,by decide,by decide⟩
private def r86 : Row := ⟨9368587,(-37931940637),(-7827618),by norm_num,by decide,by decide,by decide,by decide⟩
private def r87 : Row := ⟨15172903,(-17595745441),(-4690632),by norm_num,by decide,by decide,by decide,by decide⟩
private def r88 : Row := ⟨9793963,(-54209502304),(-9931386),by norm_num,by decide,by decide,by decide,by decide⟩
private def r89 : Row := ⟨6674743,20947259279,(-5268792),by norm_num,by decide,by decide,by decide,by decide⟩
private def r90 : Row := ⟨19230643,(-25476848080),(-6003300),by norm_num,by decide,by decide,by decide,by decide⟩
private def r91 : Row := ⟨13304197,14468632886,(-4116972),by norm_num,by decide,by decide,by decide,by decide⟩
private def r92 : Row := ⟨1131913,1246230137,(-802956),by norm_num,by decide,by decide,by decide,by decide⟩
private def r93 : Row := ⟨9368587,37931940640,(-7827618),by norm_num,by decide,by decide,by decide,by decide⟩
private def r94 : Row := ⟨18806077,(-40619814938),(-8193162),by norm_num,by decide,by decide,by decide,by decide⟩
private def r95 : Row := ⟨2762281,7410250882,(-2635410),by norm_num,by decide,by decide,by decide,by decide⟩
private def r96 : Row := ⟨1131913,(-1246230134),(-802956),by norm_num,by decide,by decide,by decide,by decide⟩
private def r97 : Row := ⟨9800407,(-41675266961),(-8334480),by norm_num,by decide,by decide,by decide,by decide⟩
private def r98 : Row := ⟨13304197,(-14468632883),(-4116972),by norm_num,by decide,by decide,by decide,by decide⟩
private def r99 : Row := ⟨50278303,50826268900,(-9513750),by norm_num,by decide,by decide,by decide,by decide⟩
private def r100 : Row := ⟨6674743,(-20947259276),(-5268792),by norm_num,by decide,by decide,by decide,by decide⟩
private def r101 : Row := ⟨10106281,41355704746,(-8291820),by norm_num,by decide,by decide,by decide,by decide⟩
private def r102 : Row := ⟨58136431,(-60082241585),(-10636294),by norm_num,by decide,by decide,by decide,by decide⟩
private def r103 : Row := ⟨2776309,8825089501,(-2961004),by norm_num,by decide,by decide,by decide,by decide⟩
private def r104 : Row := ⟨23293561,73040188666,(-12115300),by norm_num,by decide,by decide,by decide,by decide⟩
private def r105 : Row := ⟨1339069,(-2778550802),(-1370372),by norm_num,by decide,by decide,by decide,by decide⟩
private def r106 : Row := ⟨25121209,(-35022400838),(-7422044),by norm_num,by decide,by decide,by decide,by decide⟩
private def r107 : Row := ⟨1499593,9509160961,(-3112106),by norm_num,by decide,by decide,by decide,by decide⟩
private def r108 : Row := ⟨58816201,(-61555039199),(-10809410),by norm_num,by decide,by decide,by decide,by decide⟩
private def r109 : Row := ⟨10049161,(-88890605063),(-13810100),by norm_num,by decide,by decide,by decide,by decide⟩
private def r110 : Row := ⟨35777839,47592702199,(-9105836),by norm_num,by decide,by decide,by decide,by decide⟩
private def r111 : Row := ⟨70184629,75071753702,(-12338924),by norm_num,by decide,by decide,by decide,by decide⟩
private def r112 : Row := ⟨9515269,(-13811307571),(-3991316),by norm_num,by decide,by decide,by decide,by decide⟩
private def r113 : Row := ⟨26388217,39167676602,(-7996712),by norm_num,by decide,by decide,by decide,by decide⟩
private def r114 : Row := ⟨17682823,21095150759,(-5293562),by norm_num,by decide,by decide,by decide,by decide⟩
private def r115 : Row := ⟨10809307,88869056075,(-13807868),by norm_num,by decide,by decide,by decide,by decide⟩
private def r116 : Row := ⟨30754747,60246509867,(-10655672),by norm_num,by decide,by decide,by decide,by decide⟩
private def r117 : Row := ⟨32787493,34775469782,(-7387116),by norm_num,by decide,by decide,by decide,by decide⟩
private def r118 : Row := ⟨7225189,(-10260184267),(-3273882),by norm_num,by decide,by decide,by decide,by decide⟩
private def r119 : Row := ⟨89501911,(-92244901996),(-14155368),by norm_num,by decide,by decide,by decide,by decide⟩
private def r120 : Row := ⟨2479327,(-38131864300),(-7855098),by norm_num,by decide,by decide,by decide,by decide⟩
private def r121 : Row := ⟨21186079,48528615599,(-9224826),by norm_num,by decide,by decide,by decide,by decide⟩
private def r122 : Row := ⟨12671719,(-31218584284),(-6874404),by norm_num,by decide,by decide,by decide,by decide⟩
private def r123 : Row := ⟨3738607,(-60697797697),(-10708818),by norm_num,by decide,by decide,by decide,by decide⟩
private def r124 : Row := ⟨47711143,(-81482723593),(-13031766),by norm_num,by decide,by decide,by decide,by decide⟩
private def r125 : Row := ⟨12245257,50529174329,(-9476640),by norm_num,by decide,by decide,by decide,by decide⟩
private def r126 : Row := ⟨48595081,(-51301041590),(-9572904),by norm_num,by decide,by decide,by decide,by decide⟩
private def r127 : Row := ⟨28525117,41359654933,(-8292348),by norm_num,by decide,by decide,by decide,by decide⟩
private def r128 : Row := ⟨33422251,80274104251,(-12902580),by norm_num,by decide,by decide,by decide,by decide⟩
private def r129 : Row := ⟨2689243,(-11143690253),(-3459226),by norm_num,by decide,by decide,by decide,by decide⟩
private def r130 : Row := ⟨2679331,56527230883,(-10212484),by norm_num,by decide,by decide,by decide,by decide⟩
private def r131 : Row := ⟨12823021,75994615006,(-12439840),by norm_num,by decide,by decide,by decide,by decide⟩
private def r132 : Row := ⟨17606371,(-58613330528),(-10462220),by norm_num,by decide,by decide,by decide,by decide⟩
private def r133 : Row := ⟨53535271,(-69112685852),(-11677004),by norm_num,by decide,by decide,by decide,by decide⟩
private def r134 : Row := ⟨4873819,16786917451,(-4545764),by norm_num,by decide,by decide,by decide,by decide⟩
private def r135 : Row := ⟨1666507,(-6272249021),(-2358170),by norm_num,by decide,by decide,by decide,by decide⟩
private def r136 : Row := ⟨2849647,19960600708,(-5102018),by norm_num,by decide,by decide,by decide,by decide⟩
private def r137 : Row := ⟨25183651,(-28203486245),(-6424334),by norm_num,by decide,by decide,by decide,by decide⟩
private def r138 : Row := ⟨2839621,(-28016175346),(-6395858),by norm_num,by decide,by decide,by decide,by decide⟩
private def r139 : Row := ⟨1764661,4155398813,(-1792124),by norm_num,by decide,by decide,by decide,by decide⟩
private def r140 : Row := ⟨4534861,(-65617531387),(-11279924),by norm_num,by decide,by decide,by decide,by decide⟩
private def r141 : Row := ⟨2849647,(-19960600705),(-5102018),by norm_num,by decide,by decide,by decide,by decide⟩
private def r142 : Row := ⟨36358969,89458572026,(-13868864),by norm_num,by decide,by decide,by decide,by decide⟩
private def r143 : Row := ⟨25183651,28203486248,(-6424334),by norm_num,by decide,by decide,by decide,by decide⟩
private def r144 : Row := ⟨35354113,60450590729,(-10679722),by norm_num,by decide,by decide,by decide,by decide⟩
private def r145 : Row := ⟨1303213,(-1359569395),(-850930),by norm_num,by decide,by decide,by decide,by decide⟩
private def r146 : Row := ⟨7998019,(-19558495816),(-5033266),by norm_num,by decide,by decide,by decide,by decide⟩
private def r147 : Row := ⟨6018487,25750731023,(-6046248),by norm_num,by decide,by decide,by decide,by decide⟩
private def r148 : Row := ⟨16092961,(-35716724326),(-7519818),by norm_num,by decide,by decide,by decide,by decide⟩
private def r149 : Row := ⟨13845121,14644626281,(-4150290),by norm_num,by decide,by decide,by decide,by decide⟩
private def r150 : Row := ⟨2637997,(-3519736219),(-1604352),by norm_num,by decide,by decide,by decide,by decide⟩
private def r151 : Row := ⟨42056089,(-47315798767),(-9070482),by norm_num,by decide,by decide,by decide,by decide⟩
private def r152 : Row := ⟨4084909,88863128477,(-13807254),by norm_num,by decide,by decide,by decide,by decide⟩
private def r153 : Row := ⟨5054173,10722063374,(-3371412),by norm_num,by decide,by decide,by decide,by decide⟩
private def r154 : Row := ⟨18872773,(-39212633890),(-8002830),by norm_num,by decide,by decide,by decide,by decide⟩
private def r155 : Row := ⟨37093543,(-83699424289),(-13267056),by norm_num,by decide,by decide,by decide,by decide⟩
private def r156 : Row := ⟨71191669,79290852262,(-12797004),by norm_num,by decide,by decide,by decide,by decide⟩
private def r157 : Row := ⟨13501729,44892766498,(-8758112),by norm_num,by decide,by decide,by decide,by decide⟩
private def r158 : Row := ⟨9810793,(-81934867742),(-13079930),by norm_num,by decide,by decide,by decide,by decide⟩
private def r159 : Row := ⟨27314263,(-41438295788),(-8302856),by norm_num,by decide,by decide,by decide,by decide⟩
private def r160 : Row := ⟨12441673,18357092810,(-4824980),by norm_num,by decide,by decide,by decide,by decide⟩
private def r161 : Row := ⟨2456353,(-5964370399),(-2280356),by norm_num,by decide,by decide,by decide,by decide⟩
private def r162 : Row := ⟨10049161,88890605066,(-13810100),by norm_num,by decide,by decide,by decide,by decide⟩
private def r163 : Row := ⟨2401807,(-3170786516),(-1496480),by norm_num,by decide,by decide,by decide,by decide⟩
private def r164 : Row := ⟨78999223,79081846156,(-12774506),by norm_num,by decide,by decide,by decide,by decide⟩
private def r165 : Row := ⟨35560543,(-59422984748),(-10558346),by norm_num,by decide,by decide,by decide,by decide⟩
private def r166 : Row := ⟨13501729,(-44892766495),(-8758112),by norm_num,by decide,by decide,by decide,by decide⟩
private def r167 : Row := ⟨40811383,71407266263,(-11934050),by norm_num,by decide,by decide,by decide,by decide⟩
private def r168 : Row := ⟨9810793,81934867745,(-13079930),by norm_num,by decide,by decide,by decide,by decide⟩
private def r169 : Row := ⟨12602743,30205705652,(-6724896),by norm_num,by decide,by decide,by decide,by decide⟩
private def r170 : Row := ⟨9225487,(-9794051665),(-3173958),by norm_num,by decide,by decide,by decide,by decide⟩
private def r171 : Row := ⟨7275181,9192650846,(-3042660),by norm_num,by decide,by decide,by decide,by decide⟩
private def r172 : Row := ⟨11129863,(-63410235716),(-11025522),by norm_num,by decide,by decide,by decide,by decide⟩
private def r173 : Row := ⟨2253919,5142408199,(-2065716),by norm_num,by decide,by decide,by decide,by decide⟩
private def r174 : Row := ⟨37573897,(-47756666270),(-9126738),by norm_num,by decide,by decide,by decide,by decide⟩
private def r175 : Row := ⟨64544413,68649929389,(-11624822),by norm_num,by decide,by decide,by decide,by decide⟩
private def r176 : Row := ⟨1764661,(-4155398810),(-1792124),by norm_num,by decide,by decide,by decide,by decide⟩
private def r177 : Row := ⟨14246923,73442977435,(-12159800),by norm_num,by decide,by decide,by decide,by decide⟩
private def r178 : Row := ⟨4873819,(-16786917448),(-4545764),by norm_num,by decide,by decide,by decide,by decide⟩
private def r179 : Row := ⟨53535271,69112685855,(-11677004),by norm_num,by decide,by decide,by decide,by decide⟩
private def r180 : Row := ⟨38121583,43253846327,(-8543636),by norm_num,by decide,by decide,by decide,by decide⟩
private def r181 : Row := ⟨15768631,24862468663,(-5906394),by norm_num,by decide,by decide,by decide,by decide⟩
private def r182 : Row := ⟨52395283,63136823896,(-10993806),by norm_num,by decide,by decide,by decide,by decide⟩
private def r183 : Row := ⟨1339069,2778550805,(-1370372),by norm_num,by decide,by decide,by decide,by decide⟩
private def r184 : Row := ⟨1499593,(-9509160958),(-3112106),by norm_num,by decide,by decide,by decide,by decide⟩
private def r185 : Row := ⟨95940913,100155122705,(-14953460),by norm_num,by decide,by decide,by decide,by decide⟩
private def r186 : Row := ⟨66174253,68536221629,(-11611982),by norm_num,by decide,by decide,by decide,by decide⟩
private def r187 : Row := ⟨3498301,(-31566608299),(-6925400),by norm_num,by decide,by decide,by decide,by decide⟩
private def r188 : Row := ⟨17420323,(-25893567733),(-6068586),by norm_num,by decide,by decide,by decide,by decide⟩
private def r189 : Row := ⟨80646961,95015226641,(-14437380),by norm_num,by decide,by decide,by decide,by decide⟩
private def r190 : Row := ⟨41123911,43473362839,(-8572518),by norm_num,by decide,by decide,by decide,by decide⟩
private def r191 : Row := ⟨54217057,63254550625,(-11007468),by norm_num,by decide,by decide,by decide,by decide⟩
private def r192 : Row := ⟨12939007,(-33198778721),(-7162110),by norm_num,by decide,by decide,by decide,by decide⟩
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
private def t48 : Triple := ⟨r144,r145,r146,by decide⟩
private def t49 : Triple := ⟨r147,r148,r149,by decide⟩
private def t50 : Triple := ⟨r150,r151,r152,by decide⟩
private def t51 : Triple := ⟨r153,r154,r155,by decide⟩
private def t52 : Triple := ⟨r12,r14,r156,by decide⟩
private def t53 : Triple := ⟨r157,r158,r159,by decide⟩
private def t54 : Triple := ⟨r160,r161,r162,by decide⟩
private def t55 : Triple := ⟨r163,r164,r165,by decide⟩
private def t56 : Triple := ⟨r166,r167,r168,by decide⟩
private def t57 : Triple := ⟨r169,r170,r171,by decide⟩
private def t58 : Triple := ⟨r172,r173,r174,by decide⟩
private def t59 : Triple := ⟨r175,r176,r177,by decide⟩
private def t60 : Triple := ⟨r178,r179,r180,by decide⟩
private def t61 : Triple := ⟨r181,r182,r12,by decide⟩
private def t62 : Triple := ⟨r183,r184,r4,by decide⟩
private def t63 : Triple := ⟨r185,r186,r187,by decide⟩
private def t64 : Triple := ⟨r188,r123,r189,by decide⟩
private def t65 : Triple := ⟨r190,r191,r192,by decide⟩
private def catalog : Array Triple := #[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t61,t62,t63,t64,t65]
private def pick (n : Nat) : Triple := catalog[n]?.getD t0
private def line0 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check0 : ∀ c : Fin 27, !hard 0 c.val || covers (pick ((line0)[c.val]?.getD 0)) 0 c.val := by decide
private def line1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check1 : ∀ c : Fin 27, !hard 1 c.val || covers (pick ((line1)[c.val]?.getD 0)) 1 c.val := by decide
private def line2 : Array Nat := #[1,2,1,1,3,1,1,4,1,1,2,1,1,3,1,1,4,1,1,2,1,1,3,1,1,4,1]
private theorem check2 : ∀ c : Fin 27, !hard 2 c.val || covers (pick ((line2)[c.val]?.getD 0)) 2 c.val := by decide
private def line3 : Array Nat := #[5,0,6,7,0,5,8,0,6,9,0,6,10,0,6,11,0,6,12,0,6,13,0,6,14,0,6]
private theorem check3 : ∀ c : Fin 27, !hard 3 c.val || covers (pick ((line3)[c.val]?.getD 0)) 3 c.val := by decide
private def line4 : Array Nat := #[0,0,15,0,0,15,0,0,16,0,0,15,0,0,15,0,0,16,0,0,15,0,0,15,0,0,16]
private theorem check4 : ∀ c : Fin 27, !hard 4 c.val || covers (pick ((line4)[c.val]?.getD 0)) 4 c.val := by decide
private def line5 : Array Nat := #[0,17,0,0,18,0,0,18,0,0,17,0,0,18,0,0,18,0,0,17,0,0,18,0,0,18,0]
private theorem check5 : ∀ c : Fin 27, !hard 5 c.val || covers (pick ((line5)[c.val]?.getD 0)) 5 c.val := by decide
private def line6 : Array Nat := #[19,5,0,20,5,0,21,5,0,22,5,0,23,5,0,24,5,0,25,5,0,26,5,0,27,5,0]
private theorem check6 : ∀ c : Fin 27, !hard 6 c.val || covers (pick ((line6)[c.val]?.getD 0)) 6 c.val := by decide
private def line7 : Array Nat := #[15,15,28,15,15,29,15,15,30,15,15,28,15,15,29,15,15,30,15,15,28,15,15,29,15,15,30]
private theorem check7 : ∀ c : Fin 27, !hard 7 c.val || covers (pick ((line7)[c.val]?.getD 0)) 7 c.val := by decide
private def line8 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2]
private theorem check8 : ∀ c : Fin 27, !hard 8 c.val || covers (pick ((line8)[c.val]?.getD 0)) 8 c.val := by decide
private def line9 : Array Nat := #[5,6,5,5,6,5,5,5,5,5,6,5,5,6,5,5,5,5,5,6,5,5,6,5,5,5,5]
private theorem check9 : ∀ c : Fin 27, !hard 9 c.val || covers (pick ((line9)[c.val]?.getD 0)) 9 c.val := by decide
private def line10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check10 : ∀ c : Fin 27, !hard 10 c.val || covers (pick ((line10)[c.val]?.getD 0)) 10 c.val := by decide
private def line11 : Array Nat := #[1,31,1,1,32,1,1,33,1,1,31,1,1,32,1,1,33,1,1,31,1,1,32,1,1,33,1]
private theorem check11 : ∀ c : Fin 27, !hard 11 c.val || covers (pick ((line11)[c.val]?.getD 0)) 11 c.val := by decide
private def line12 : Array Nat := #[8,0,5,5,0,6,10,0,6,11,0,6,34,0,6,13,0,6,14,0,6,12,0,6,7,0,6]
private theorem check12 : ∀ c : Fin 27, !hard 12 c.val || covers (pick ((line12)[c.val]?.getD 0)) 12 c.val := by decide
private def line13 : Array Nat := #[0,0,35,0,0,36,0,0,35,0,0,35,0,0,36,0,0,35,0,0,35,0,0,36,0,0,35]
private theorem check13 : ∀ c : Fin 27, !hard 13 c.val || covers (pick ((line13)[c.val]?.getD 0)) 13 c.val := by decide
private def line14 : Array Nat := #[0,37,0,0,38,0,0,38,0,0,37,0,0,38,0,0,38,0,0,37,0,0,38,0,0,38,0]
private theorem check14 : ∀ c : Fin 27, !hard 14 c.val || covers (pick ((line14)[c.val]?.getD 0)) 14 c.val := by decide
private def line15 : Array Nat := #[21,5,0,19,5,0,20,5,0,6,5,0,22,5,0,23,5,0,24,5,0,25,5,0,26,5,0]
private theorem check15 : ∀ c : Fin 27, !hard 15 c.val || covers (pick ((line15)[c.val]?.getD 0)) 15 c.val := by decide
private def line16 : Array Nat := #[15,15,39,15,15,40,15,15,41,15,15,39,15,15,40,15,15,41,15,15,39,15,15,40,15,15,41]
private theorem check16 : ∀ c : Fin 27, !hard 16 c.val || covers (pick ((line16)[c.val]?.getD 0)) 16 c.val := by decide
private def line17 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2]
private theorem check17 : ∀ c : Fin 27, !hard 17 c.val || covers (pick ((line17)[c.val]?.getD 0)) 17 c.val := by decide
private def line18 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check18 : ∀ c : Fin 27, !hard 18 c.val || covers (pick ((line18)[c.val]?.getD 0)) 18 c.val := by decide
private def line19 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check19 : ∀ c : Fin 27, !hard 19 c.val || covers (pick ((line19)[c.val]?.getD 0)) 19 c.val := by decide
private def line20 : Array Nat := #[1,42,1,1,42,1,1,42,1,1,42,1,1,42,1,1,42,1,1,42,1,1,42,1,1,42,1]
private theorem check20 : ∀ c : Fin 27, !hard 20 c.val || covers (pick ((line20)[c.val]?.getD 0)) 20 c.val := by decide
private def line21 : Array Nat := #[7,0,6,8,0,6,9,0,6,10,0,6,11,0,6,5,0,5,13,0,6,14,0,6,43,0,6]
private theorem check21 : ∀ c : Fin 27, !hard 21 c.val || covers (pick ((line21)[c.val]?.getD 0)) 21 c.val := by decide
private def line22 : Array Nat := #[0,0,44,0,0,44,0,0,45,0,0,44,0,0,44,0,0,45,0,0,44,0,0,44,0,0,45]
private theorem check22 : ∀ c : Fin 27, !hard 22 c.val || covers (pick ((line22)[c.val]?.getD 0)) 22 c.val := by decide
private def line23 : Array Nat := #[0,46,0,0,47,0,0,47,0,0,46,0,0,47,0,0,47,0,0,46,0,0,47,0,0,47,0]
private theorem check23 : ∀ c : Fin 27, !hard 23 c.val || covers (pick ((line23)[c.val]?.getD 0)) 23 c.val := by decide
private def line24 : Array Nat := #[20,5,0,48,5,0,22,5,0,23,5,0,21,5,0,25,5,0,26,5,0,27,5,0,19,5,0]
private theorem check24 : ∀ c : Fin 27, !hard 24 c.val || covers (pick ((line24)[c.val]?.getD 0)) 24 c.val := by decide
private def line25 : Array Nat := #[15,15,49,15,15,50,15,15,51,15,15,49,15,15,50,15,15,51,15,15,49,15,15,50,15,15,51]
private theorem check25 : ∀ c : Fin 27, !hard 25 c.val || covers (pick ((line25)[c.val]?.getD 0)) 25 c.val := by decide
private def line26 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2]
private theorem check26 : ∀ c : Fin 27, !hard 26 c.val || covers (pick ((line26)[c.val]?.getD 0)) 26 c.val := by decide
private def line27 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check27 : ∀ c : Fin 27, !hard 27 c.val || covers (pick ((line27)[c.val]?.getD 0)) 27 c.val := by decide
private def line28 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check28 : ∀ c : Fin 27, !hard 28 c.val || covers (pick ((line28)[c.val]?.getD 0)) 28 c.val := by decide
private def line29 : Array Nat := #[1,52,1,1,2,1,1,3,1,1,52,1,1,2,1,1,3,1,1,52,1,1,2,1,1,3,1]
private theorem check29 : ∀ c : Fin 27, !hard 29 c.val || covers (pick ((line29)[c.val]?.getD 0)) 29 c.val := by decide
private def line30 : Array Nat := #[12,0,6,13,0,6,14,0,6,5,0,6,7,0,6,8,0,6,9,0,6,10,0,5,11,0,6]
private theorem check30 : ∀ c : Fin 27, !hard 30 c.val || covers (pick ((line30)[c.val]?.getD 0)) 30 c.val := by decide
private def line31 : Array Nat := #[0,0,53,0,0,53,0,0,15,0,0,53,0,0,53,0,0,15,0,0,53,0,0,53,0,0,15]
private theorem check31 : ∀ c : Fin 27, !hard 31 c.val || covers (pick ((line31)[c.val]?.getD 0)) 31 c.val := by decide
private def line32 : Array Nat := #[0,54,0,0,17,0,0,17,0,0,54,0,0,17,0,0,17,0,0,54,0,0,17,0,0,17,0]
private theorem check32 : ∀ c : Fin 27, !hard 32 c.val || covers (pick ((line32)[c.val]?.getD 0)) 32 c.val := by decide
private def line33 : Array Nat := #[25,5,0,26,5,0,27,5,0,19,5,0,20,5,0,21,5,0,22,5,0,23,5,0,24,5,0]
private theorem check33 : ∀ c : Fin 27, !hard 33 c.val || covers (pick ((line33)[c.val]?.getD 0)) 33 c.val := by decide
private def line34 : Array Nat := #[0,15,29,0,15,30,0,15,28,0,15,29,0,15,30,0,15,28,0,15,29,0,15,30,0,15,28]
private theorem check34 : ∀ c : Fin 27, !hard 34 c.val || covers (pick ((line34)[c.val]?.getD 0)) 34 c.val := by decide
private def line35 : Array Nat := #[2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check35 : ∀ c : Fin 27, !hard 35 c.val || covers (pick ((line35)[c.val]?.getD 0)) 35 c.val := by decide
private def line36 : Array Nat := #[5,5,5,5,5,5,5,6,5,5,5,5,5,5,5,5,6,5,5,5,5,5,5,5,5,6,5]
private theorem check36 : ∀ c : Fin 27, !hard 36 c.val || covers (pick ((line36)[c.val]?.getD 0)) 36 c.val := by decide
private def line37 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check37 : ∀ c : Fin 27, !hard 37 c.val || covers (pick ((line37)[c.val]?.getD 0)) 37 c.val := by decide
private def line38 : Array Nat := #[1,32,1,1,33,1,1,31,1,1,32,1,1,33,1,1,31,1,1,32,1,1,33,1,1,31,1]
private theorem check38 : ∀ c : Fin 27, !hard 38 c.val || covers (pick ((line38)[c.val]?.getD 0)) 38 c.val := by decide
private def line39 : Array Nat := #[14,0,6,12,0,6,7,0,6,8,0,6,5,0,6,10,0,6,11,0,5,34,0,6,13,0,6]
private theorem check39 : ∀ c : Fin 27, !hard 39 c.val || covers (pick ((line39)[c.val]?.getD 0)) 39 c.val := by decide
private def line40 : Array Nat := #[0,0,55,0,0,35,0,0,55,0,0,55,0,0,35,0,0,55,0,0,55,0,0,35,0,0,55]
private theorem check40 : ∀ c : Fin 27, !hard 40 c.val || covers (pick ((line40)[c.val]?.getD 0)) 40 c.val := by decide
private def line41 : Array Nat := #[0,56,0,0,37,0,0,37,0,0,56,0,0,37,0,0,37,0,0,56,0,0,37,0,0,37,0]
private theorem check41 : ∀ c : Fin 27, !hard 41 c.val || covers (pick ((line41)[c.val]?.getD 0)) 41 c.val := by decide
private def line42 : Array Nat := #[24,5,0,25,5,0,26,5,0,21,5,0,19,5,0,20,5,0,6,5,0,22,5,0,23,5,0]
private theorem check42 : ∀ c : Fin 27, !hard 42 c.val || covers (pick ((line42)[c.val]?.getD 0)) 42 c.val := by decide
private def line43 : Array Nat := #[15,15,57,15,15,39,15,15,40,15,15,57,15,15,39,15,15,40,15,15,57,15,15,39,15,15,40]
private theorem check43 : ∀ c : Fin 27, !hard 43 c.val || covers (pick ((line43)[c.val]?.getD 0)) 43 c.val := by decide
private def line44 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check44 : ∀ c : Fin 27, !hard 44 c.val || covers (pick ((line44)[c.val]?.getD 0)) 44 c.val := by decide
private def line45 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check45 : ∀ c : Fin 27, !hard 45 c.val || covers (pick ((line45)[c.val]?.getD 0)) 45 c.val := by decide
private def line46 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check46 : ∀ c : Fin 27, !hard 46 c.val || covers (pick ((line46)[c.val]?.getD 0)) 46 c.val := by decide
private def line47 : Array Nat := #[1,58,1,1,58,1,1,58,1,1,58,1,1,58,1,1,58,1,1,58,1,1,58,1,1,58,1]
private theorem check47 : ∀ c : Fin 27, !hard 47 c.val || covers (pick ((line47)[c.val]?.getD 0)) 47 c.val := by decide
private def line48 : Array Nat := #[13,0,6,14,0,6,43,0,5,7,0,6,8,0,6,9,0,6,10,0,6,11,0,6,5,0,6]
private theorem check48 : ∀ c : Fin 27, !hard 48 c.val || covers (pick ((line48)[c.val]?.getD 0)) 48 c.val := by decide
private def line49 : Array Nat := #[0,0,59,0,0,59,0,0,44,0,0,59,0,0,59,0,0,44,0,0,59,0,0,59,0,0,44]
private theorem check49 : ∀ c : Fin 27, !hard 49 c.val || covers (pick ((line49)[c.val]?.getD 0)) 49 c.val := by decide
private def line50 : Array Nat := #[0,60,0,0,46,0,0,46,0,0,60,0,0,46,0,0,46,0,0,60,0,0,46,0,0,46,0]
private theorem check50 : ∀ c : Fin 27, !hard 50 c.val || covers (pick ((line50)[c.val]?.getD 0)) 50 c.val := by decide
private def line51 : Array Nat := #[26,5,0,27,5,0,19,5,0,20,5,0,48,5,0,22,5,0,23,5,0,21,5,0,25,5,0]
private theorem check51 : ∀ c : Fin 27, !hard 51 c.val || covers (pick ((line51)[c.val]?.getD 0)) 51 c.val := by decide
private def line52 : Array Nat := #[15,15,50,15,15,51,15,15,49,15,15,50,15,15,51,15,15,49,15,15,50,15,15,51,15,15,49]
private theorem check52 : ∀ c : Fin 27, !hard 52 c.val || covers (pick ((line52)[c.val]?.getD 0)) 52 c.val := by decide
private def line53 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check53 : ∀ c : Fin 27, !hard 53 c.val || covers (pick ((line53)[c.val]?.getD 0)) 53 c.val := by decide
private def line54 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check54 : ∀ c : Fin 27, !hard 54 c.val || covers (pick ((line54)[c.val]?.getD 0)) 54 c.val := by decide
private def line55 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check55 : ∀ c : Fin 27, !hard 55 c.val || covers (pick ((line55)[c.val]?.getD 0)) 55 c.val := by decide
private def line56 : Array Nat := #[1,3,1,1,61,1,1,2,1,1,3,1,1,61,1,1,2,1,1,3,1,1,61,1,1,2,1]
private theorem check56 : ∀ c : Fin 27, !hard 56 c.val || covers (pick ((line56)[c.val]?.getD 0)) 56 c.val := by decide
private def line57 : Array Nat := #[9,0,6,10,0,6,11,0,6,12,0,6,13,0,5,14,0,6,5,0,6,7,0,6,8,0,6]
private theorem check57 : ∀ c : Fin 27, !hard 57 c.val || covers (pick ((line57)[c.val]?.getD 0)) 57 c.val := by decide
private def line58 : Array Nat := #[0,0,16,0,0,16,0,0,53,0,0,16,0,0,16,0,0,53,0,0,16,0,0,16,0,0,53]
private theorem check58 : ∀ c : Fin 27, !hard 58 c.val || covers (pick ((line58)[c.val]?.getD 0)) 58 c.val := by decide
private def line59 : Array Nat := #[0,18,0,0,62,0,0,63,0,0,18,0,0,62,0,0,63,0,0,18,0,0,62,0,0,63,0]
private theorem check59 : ∀ c : Fin 27, !hard 59 c.val || covers (pick ((line59)[c.val]?.getD 0)) 59 c.val := by decide
private def line60 : Array Nat := #[22,5,0,23,5,0,24,5,0,25,5,0,26,5,0,27,5,0,19,5,0,20,5,0,21,5,0]
private theorem check60 : ∀ c : Fin 27, !hard 60 c.val || covers (pick ((line60)[c.val]?.getD 0)) 60 c.val := by decide
private def line61 : Array Nat := #[15,15,30,15,15,28,15,15,29,15,15,30,15,15,28,15,15,29,15,15,30,15,15,28,15,15,29]
private theorem check61 : ∀ c : Fin 27, !hard 61 c.val || covers (pick ((line61)[c.val]?.getD 0)) 61 c.val := by decide
private def line62 : Array Nat := #[2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1]
private theorem check62 : ∀ c : Fin 27, !hard 62 c.val || covers (pick ((line62)[c.val]?.getD 0)) 62 c.val := by decide
private def line63 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check63 : ∀ c : Fin 27, !hard 63 c.val || covers (pick ((line63)[c.val]?.getD 0)) 63 c.val := by decide
private def line64 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check64 : ∀ c : Fin 27, !hard 64 c.val || covers (pick ((line64)[c.val]?.getD 0)) 64 c.val := by decide
private def line65 : Array Nat := #[1,33,1,1,31,1,1,32,1,1,33,1,1,31,1,1,32,1,1,33,1,1,31,1,1,32,1]
private theorem check65 : ∀ c : Fin 27, !hard 65 c.val || covers (pick ((line65)[c.val]?.getD 0)) 65 c.val := by decide
private def line66 : Array Nat := #[11,0,6,34,0,6,13,0,6,14,0,5,12,0,6,7,0,6,8,0,6,5,0,6,10,0,6]
private theorem check66 : ∀ c : Fin 27, !hard 66 c.val || covers (pick ((line66)[c.val]?.getD 0)) 66 c.val := by decide
private def line67 : Array Nat := #[0,0,36,0,0,55,0,0,36,0,0,36,0,0,55,0,0,36,0,0,36,0,0,55,0,0,36]
private theorem check67 : ∀ c : Fin 27, !hard 67 c.val || covers (pick ((line67)[c.val]?.getD 0)) 67 c.val := by decide
private def line68 : Array Nat := #[0,38,0,0,56,0,0,56,0,0,38,0,0,56,0,0,56,0,0,38,0,0,56,0,0,56,0]
private theorem check68 : ∀ c : Fin 27, !hard 68 c.val || covers (pick ((line68)[c.val]?.getD 0)) 68 c.val := by decide
private def line69 : Array Nat := #[6,5,0,22,5,0,23,5,0,24,5,0,25,5,0,26,5,0,21,5,0,19,5,0,20,5,0]
private theorem check69 : ∀ c : Fin 27, !hard 69 c.val || covers (pick ((line69)[c.val]?.getD 0)) 69 c.val := by decide
private def line70 : Array Nat := #[15,15,40,15,15,64,15,15,39,15,15,40,15,15,64,15,15,39,15,15,40,15,15,64,15,15,39]
private theorem check70 : ∀ c : Fin 27, !hard 70 c.val || covers (pick ((line70)[c.val]?.getD 0)) 70 c.val := by decide
private def line71 : Array Nat := #[2,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
private theorem check71 : ∀ c : Fin 27, !hard 71 c.val || covers (pick ((line71)[c.val]?.getD 0)) 71 c.val := by decide
private def line72 : Array Nat := #[5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5,5,6,5]
private theorem check72 : ∀ c : Fin 27, !hard 72 c.val || covers (pick ((line72)[c.val]?.getD 0)) 72 c.val := by decide
private def line73 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem check73 : ∀ c : Fin 27, !hard 73 c.val || covers (pick ((line73)[c.val]?.getD 0)) 73 c.val := by decide
private def line74 : Array Nat := #[1,65,1,1,65,1,1,65,1,1,65,1,1,65,1,1,65,1,1,65,1,1,65,1,1,65,1]
private theorem check74 : ∀ c : Fin 27, !hard 74 c.val || covers (pick ((line74)[c.val]?.getD 0)) 74 c.val := by decide
private def line75 : Array Nat := #[10,0,6,11,0,6,5,0,6,13,0,6,14,0,6,43,0,6,7,0,6,8,0,6,9,0,5]
private theorem check75 : ∀ c : Fin 27, !hard 75 c.val || covers (pick ((line75)[c.val]?.getD 0)) 75 c.val := by decide
private def line76 : Array Nat := #[0,0,45,0,0,45,0,0,59,0,0,45,0,0,45,0,0,59,0,0,45,0,0,45,0,0,59]
private theorem check76 : ∀ c : Fin 27, !hard 76 c.val || covers (pick ((line76)[c.val]?.getD 0)) 76 c.val := by decide
private def line77 : Array Nat := #[0,47,0,0,60,0,0,60,0,0,47,0,0,60,0,0,60,0,0,47,0,0,60,0,0,60,0]
private theorem check77 : ∀ c : Fin 27, !hard 77 c.val || covers (pick ((line77)[c.val]?.getD 0)) 77 c.val := by decide
private def line78 : Array Nat := #[23,5,0,21,5,0,25,5,0,26,5,0,27,5,0,19,5,0,20,5,0,48,5,0,22,5,0]
private theorem check78 : ∀ c : Fin 27, !hard 78 c.val || covers (pick ((line78)[c.val]?.getD 0)) 78 c.val := by decide
private def line79 : Array Nat := #[15,15,51,15,15,49,15,15,50,15,15,51,15,15,49,15,15,50,15,15,51,15,15,49,15,15,50]
private theorem check79 : ∀ c : Fin 27, !hard 79 c.val || covers (pick ((line79)[c.val]?.getD 0)) 79 c.val := by decide
private def line80 : Array Nat := #[2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]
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
end ThreeCubesResearch.HighPrimeDirectionKernel
