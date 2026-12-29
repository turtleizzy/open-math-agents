import BoundedThreeReturnPolynomial
import Mathlib.Tactic

/-! A degree-eleven common denominator prime to three for all levels
of valuation one, with a simultaneous parity conclusion. -/
namespace ThreeCubesResearch.AGI.Short
open ThreeCubesResearch.BoundedThreeReturnPolynomial

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

def Valid (r m : ℤ) (d x y z : List ℤ) : Prop :=
  Chart r m d x y z ∧ d.length≤12 ∧ x.length≤13 ∧ y.length≤13 ∧ z.length≤12 ∧
  mass d≤10^17 ∧ mass x≤10^17 ∧ mass y≤10^17 ∧ mass z≤10^17 ∧
  (((d.headD 0)%6=5 ∧ d.tail.all (fun v => v%6==0)) ∨
    ((d.headD 0)%12=10 ∧ d.tail.all (fun v => v%12==0)))

def Bound (k : ℤ) : Prop :=
  ∃ d x y z : ℤ, ¬(3:ℤ)∣d ∧ (k%4≠2 → ¬(2:ℤ)∣d) ∧ ¬(4:ℤ)∣d ∧
    x^3+y^3+z^3=d^3*(3*k) ∧
    d.natAbs≤10^17*k.natAbs^11 ∧ x.natAbs≤10^17*k.natAbs^12 ∧
    y.natAbs≤10^17*k.natAbs^12 ∧ z.natAbs≤10^17*k.natAbs^11

private theorem tail_multiple (m t : ℤ) (p : List ℤ)
    (h : p.all (fun v => v%m==0)) : m∣eval t p := by
  induction p with
  | nil => simp [eval]
  | cons a as ih =>
    simp at h
    exact dvd_add h.1 (dvd_mul_of_dvd_right (ih (by simpa using h.2)) _)

private theorem row {r m : ℤ} {d x y z : List ℤ}
    (h : Valid r m d x y z) (k t : ℤ)
    (he : k=r+m*t) (ht : 1+t.natAbs≤k.natAbs)
    (hp : (d.headD 0)%12=10 → k%4=2) : Bound k := by
  obtain ⟨cert,hd,hx,hy,hz,md,mx,my,mz,hpar⟩ := h
  obtain ⟨hu,eqn,_⟩ := use_chart cert t
  rw [← he] at eqn
  have hh : (k%4≠2 → ¬(2:ℤ)∣eval t d) ∧ ¬(4:ℤ)∣eval t d := by
    cases d with
    | nil => simp [eval] at hu
    | cons c cs =>
      change (k%4≠2 → ¬(2:ℤ)∣c+t*eval t cs) ∧ ¬(4:ℤ)∣c+t*eval t cs
      rcases hpar with ⟨h0,h1⟩|⟨h0,h1⟩
      · change c%6=5 at h0
        have h6 : (6:ℤ)∣t*eval t cs := dvd_mul_of_dvd_right (tail_multiple 6 t cs h1) _
        omega
      · have h2 := hp h0
        change c%12=10 at h0
        have h12 : (12:ℤ)∣t*eval t cs := dvd_mul_of_dvd_right (tail_multiple 12 t cs h1) _
        omega
  exact ⟨_,_,_,_,hu,hh.1,hh.2,eqn,
    (bound 11 t d hd).trans (by gcongr),
    (bound 12 t x hx).trans (by gcongr),
    (bound 12 t y hy).trans (by gcongr),
    (bound 11 t z hz).trans (by gcongr)⟩

private def xOdd : List ℤ := [-305282341645927,
  158716815444411,
  817760955302028,
  521317984966704,
  -954733813937856,
  -105050190090240,
  524496931209216,
  -13858318024704,
  -42569812279296,
  1261760937984,
  1105169743872,
  -61152952320,
  -16307453952]

private def yOdd : List ℤ := [318781950670811,
  -122730854954691,
  -1004149422885132,
  -61619098205232,
  733655430403776,
  307569197371392,
  -511473228005376,
  -14051974348800,
  33224621948928,
  -2066941476864,
  -1203014467584,
  61152952320,
  16307453952]

private def zOdd : List ℤ := [8779560316553,
  86333710741038,
  277516276268256,
  400135691407968,
  -456252275515392,
  -774830556905472,
  268483713564672,
  71178750590976,
  -19879550779392,
  -2944005046272,
  611529523200,
  73383542784]

private def dOdd : List ℤ := [109552099859975,
  -154488485237460,
  -86156527657632,
  264403754872128,
  251056467855360,
  -128587158208512,
  -42048153649152,
  -10447185641472,
  1668937678848,
  735534120960,
  -57076088832,
  -16307453952]

private theorem certOdd : Valid (1) 6 dOdd xOdd yOdd zOdd := by
  unfold Valid Chart dOdd xOdd yOdd zOdd
  decide +kernel

private def xEven : List ℤ := [-587234836989479,
  158613937272678,
  -1565945976296376,
  1803374934240096,
  2295853296902784,
  -2904831714484224,
  553833356525568,
  300683126439936,
  -70115618193408,
  -9312971784192,
  2344875982848,
  73383542784,
  -32614907904]

private def yEven : List ℤ := [330609937048279,
  1313462103536010,
  -1302167111733576,
  856483390770336,
  -3484783992726144,
  3058361565437952,
  -448906200809472,
  -293300096532480,
  56470356099072,
  8681057943552,
  -2540565430272,
  -73383542784,
  32614907904]

private def zEven : List ℤ := [-31519737628484,
  106966174832172,
  317390517572256,
  -2219085441039168,
  4205334766583808,
  -2189812997652480,
  -163839731761152,
  233083002028032,
  -2530713010176,
  -9985257897984,
  415840075776,
  146767085568]

private def dEven : List ℤ := [302691540598594,
  -58154009615496,
  45014642486016,
  -957644330124672,
  929620845711360,
  -125697799323648,
  -4074466443264,
  -19966658347008,
  -3893461254144,
  1593374146560,
  65229815808,
  -32614907904]

private theorem certEven : Valid (-2) 6 dEven xEven yEven zEven := by
  unfold Valid Chart dEven xEven yEven zEven
  decide +kernel

private def xFour : List ℤ := [-580220209663165,
  330900460576134,
  380161066953600,
  -111744993352284,
  14168892796776,
  64159319984256,
  13344908855040,
  -1294218238464,
  -268481516544,
  4276371456,
  2546712576,
  11943936,
  -7962624]

private def yFour : List ℤ := [610991353312865,
  -97873429470798,
  -57942409033152,
  311735281239900,
  41983013043864,
  -54524569080960,
  -14797695354624,
  1124716534272,
  329487160320,
  -6466093056,
  -2355609600,
  -11943936,
  7962624]

private def zFour : List ℤ := [5351746863812,
  34541149220640,
  29235048033492,
  74742917946840,
  -90002479197312,
  -66770664318720,
  -3545757172224,
  1613465920512,
  91600035840,
  -16486612992,
  -800243712,
  71663616]

private def dFour : List ℤ := [139754786837789,
  39904602308052,
  -43115294538564,
  6922971732888,
  23652926461440,
  2509779748608,
  -341402955264,
  94094631936,
  -408195072,
  -1605795840,
  -11943936,
  7962624]

private theorem certFour : Valid (4) 24 dFour xFour yFour zFour := by
  unfold Valid Chart dFour xFour yFour zFour
  decide +kernel

private def xEight : List ℤ := [-637563901341622,
  -122730854954691,
  502074711442566,
  -15404774551308,
  -91706928800472,
  19223074835712,
  15983538375168,
  -219562099200,
  -259567358976,
  -8073990144,
  2349637632,
  59719680,
  -7962624]

private def yEight : List ℤ := [610564683291854,
  158716815444411,
  -408880477651014,
  130329496241676,
  119341726742232,
  -6565636880640,
  -16390529100288,
  -216536219136,
  332576658432,
  4928753664,
  -2158534656,
  -59719680,
  7962624]

private def zEight : List ℤ := [-17559120633106,
  86333710741038,
  -138758138134128,
  100033922851992,
  57031534439424,
  -48426909806592,
  -8390116048896,
  1112167977984,
  155308990464,
  -11500019712,
  -1194393600,
  71663616]

private def dEight : List ℤ := [109552099859975,
  77244242618730,
  -21539131914408,
  -33050469359016,
  15691029240960,
  4018348694016,
  -657002400768,
  81618637824,
  6519287808,
  -1436590080,
  -55738368,
  7962624]

private theorem certEight : Valid (-8) 24 dEight xEight yEight zEight := by
  unfold Valid Chart dEight xEight yEight zEight
  decide +kernel

private theorem one (k : ℤ) (h : k%3=1) : Bound k := by
  by_cases ho : k%2=1
  · apply row certOdd k ((k-1)/6) <;> first | omega | exact fun h0 => False.elim ((by decide : (dOdd.headD 0)%12 ≠ 10) h0)
  by_cases he : k%4=2
  · apply row certEven k ((k+2)/6) <;> omega
  by_cases hf : k%24=4
  · apply row certFour k ((k-4)/24) <;> first | omega | exact fun h0 => False.elim ((by decide : (dFour.headD 0)%12 ≠ 10) h0)
  apply row certEight k ((k+8)/24) <;> first | omega | exact fun h0 => False.elim ((by decide : (dEight.headD 0)%12 ≠ 10) h0)

/-- Numerator and denominator bounds with control at two and three. -/
theorem short (k : ℤ) (hk : ¬(3:ℤ)∣k) : Bound k := by
  by_cases h : k%3=1
  · exact one k h
  obtain ⟨d,x,y,z,hd,h2,h4,e,a,b,c,f⟩ := one (-k) (by omega)
  simp only [Int.natAbs_neg] at a b c f
  exact ⟨d,-x,-y,-z,hd,by omega,h4,by linear_combination -e,a,
    by simpa using b,by simpa using c,by simpa using f⟩

#print axioms certOdd
#print axioms certEven
#print axioms certFour
#print axioms certEight
#print axioms short
end ThreeCubesResearch.AGI.Short
