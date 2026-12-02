import DenominatorAvoidance

/-! Rational representations integral at the prime 3. The polynomial
identities were obtained by taking tangents at two quadratic conjugate
points on a diagonal cubic and joining the resulting points by a secant.
All five identities and the finite covering of residues are checked here. -/

namespace ThreeCubesResearch
namespace IntegralAtThree

open SumOfThreeCubes

def Representable (n : ℤ) : Prop :=
  ∃ D : ℤ, ¬3 ∣ D ∧ IsSumOfThreeCubes (D^3*n)

private def eval (coeff : List ℤ) (t : ℤ) : ℤ :=
  coeff.foldr (fun c z => c + t*z) 0

set_option maxHeartbeats 2000000 in
private theorem seed1 (t : ℤ) : Representable (1+27*t) := by
  let D := 28 + 3*t*eval [-20, 396, -108] t
  let a := eval [-49, -384, -2970, 1944, 243] t
  let b := eval [49, 192, -2214, -1944, -243] t
  let c := eval [28, 780, 756, 2916] t
  refine ⟨D,?_,a,b,c,?_⟩
  · dsimp only [D]; rw [mul_assoc]; omega
  · simp only [D,a,b,c,eval,List.foldr]
    ring

set_option maxHeartbeats 2000000 in
private theorem seed2 (t : ℤ) : Representable (2+9*t) := by
  let D := 1 + 3*t*eval [1, 0, -3, 9] t
  let a := eval [1, 3, 0, 9, -27, -81, -81] t
  let b := eval [1, 6, 0, -9, 27, 81, 81] t
  let c := eval [0, 0, 0, -18, -81] t
  refine ⟨D,?_,a,b,c,?_⟩
  · dsimp only [D]; rw [mul_assoc]; omega
  · simp only [D,a,b,c,eval,List.foldr]
    ring

set_option maxHeartbeats 2000000 in
private theorem seed3 (t : ℤ) : Representable (3+243*t) := by
  let D := 4071419398349490654849800 + 3*t*eval [
      -147537768469138502407330800,
      7237537123918654590084437400,
      -211358809759176457932762079200,
      4080198521293559679837551916600,
      -54634187958649351742282385796200,
      517382729195540647486579094685600,
      -3462227956527513773989907328481800,
      16029393301039423194346914780269400,
      -48850438315075489696517455965271200,
      88102938828888098330027771260800000,
      -71161904916515020291200000000000000] t
  let a := eval [
      -350381163901450423631686717,
      39653808451176666195439633350,
      -2039265352041106926255034464540,
      62981477938167100261231471153560,
      -1300307601404687722411099621736565,
      18895097130927046085844214195549698,
      -198034369616009299426907579064674550,
      1507369682240937678836357755351179480,
      -8264613318272232406410509424409759020,
      31811105682240217311043812156728309280,
      -81543554897400653121377634237866611128,
      124920361923208888360475463840000000000,
      -86454509931071493696000000000000000000] t
  let b := eval [
      350381721005898516636686717,
      -39653817521307281341518133350,
      2039263369380613272697958214540,
      -62981346732491125347100899028560,
      1300303536925327669223833860236565,
      -18895020632694711248319086051299698,
      198033436587803357867846977172924550,
      -1507362302654176429777734520728054480,
      8264577189986679115473749589249259020,
      -31811008348785720244867971243890309280,
      81543449454784759519894106101970611128,
      -124920361923208888360475463840000000000,
      86454509931071493696000000000000000000] t
  let c := eval [
      -1394754558184406242651900,
      25740681857186219898187050,
      5081886593716865662553601600,
      -338227867184063201395494819300,
      10270488429095590976505421689900,
      -188447155102516735854901970614350,
      2272256293464151985959535289524400,
      -18484280506905001453181951450161200,
      100708842208637009223449787508167600,
      -352432455745905213224012195136931800,
      715725772061916273337563713593984800,
      -640439367114151413598982400000000000] t
  refine ⟨D,?_,a,b,c,?_⟩
  · dsimp only [D]; rw [mul_assoc]; omega
  · simp only [D,a,b,c,eval,List.foldr]
    ring

set_option maxHeartbeats 2000000 in
private theorem seed6 (t : ℤ) : Representable (6+81*t) := by
  let D := 27328 + 3*t*eval [
      1214592,
      77142336,
      3080302560,
      85824394344,
      1747009728864,
      26336459790252,
      289202350965192,
      2153434582125162,
      8028024921862020,
      -29420089220794014,
      -628760017806779412,
      -4182660743728353786,
      -14394454008804053892,
      -21619255173711793830,
      -96357049820295732] t
  let a := eval [
      -164416,
      -25145856,
      -1822083552,
      -82981746000,
      -2655342784080,
      -63190208039256,
      -1153856767344660,
      -16430764177525194,
      -183415035091743585,
      -1597586627916265464,
      -10689080783129567496,
      -53272386498371889636,
      -187010034289702223634,
      -414856457726858972496,
      -445461935577340683420,
      -28169612910925686882,
      50031545098999707] t
  let b := eval [
      -51520,
      -6275520,
      -340088544,
      -10321558704,
      -166704384096,
      -129070196496,
      66303764680212,
      1893095542973250,
      31283135976258369,
      355786365638837664,
      2894086943659425096,
      16715019851624955276,
      65628783092819899170,
      158644434862239918768,
      184912472863261024092,
      28169612910925686882,
      -50031545098999707] t
  let c := eval [
      167552,
      25407936,
      1831572000,
      83187048816,
      2659160469600,
      63276445875744,
      1155638290896180,
      16452546395850414,
      183454087225306824,
      1594374253189343838,
      10633997307009908376,
      52815452349709612602,
      184849356640166396136,
      408460782692762212410,
      427931541026273888964,
      -15209589710095910928] t
  refine ⟨D,?_,a,b,c,?_⟩
  · dsimp only [D]; rw [mul_assoc]; omega
  · simp only [D,a,b,c,eval,List.foldr]
    ring

set_option maxHeartbeats 2000000 in
private theorem seed12 (t : ℤ) : Representable (12+81*t) := by
  let D := 70744523816345581696767164416 + 3*t*eval [
      19048542194014993910647455744,
      -40289958776653183730376781824,
      3863882832661112959101616128,
      3155711659809192295456684032,
      -15903564986413149053268395520,
      37806791356963303181859034368,
      -30545220033557124357601177920,
      11437258332386151785807005824,
      -1938865528931947602914114208,
      -13926959129685234863669544,
      68529716259596434080112392,
      -12906095353442233879088880,
      1087065488237995098701568,
      -37097879257336159632384] t
  let a := eval [
      -343262740465080924694933078016,
      -131614773829832066242720333824,
      1419207366801152290051307261952,
      -217605973852262495783106625536,
      -2116003072012430277162713730048,
      1441810687189105638589576089600,
      744901099926853311190534408704,
      -1312966378573101250727685221376,
      622592881206454763201558240640,
      -82508712455866444902652431888,
      -43859614341238532912922403536,
      25836885947777481162703349856,
      -6679083887689797975415223241,
      1031080386944965590137618568,
      -98384594151054642273637056,
      5413230664635247146468864,
      -132794127254125814317056] t
  let b := eval [
      354029884600830008312102846464,
      208578326037627875285829648384,
      -1401846231028720067803012534272,
      144152440560229264147620679680,
      2143351894621817402869447535616,
      -1465407907334296622936512358400,
      -732488441320076583378290287104,
      1314490108710314151910005640704,
      -623935700668752178164793140096,
      82566553733159196936209738256,
      43905473818513707115582516944,
      -25841448190115861395869322848,
      6678590659453005263374730697,
      -1031010096226372742677262472,
      98384594151054642273637056,
      -5413230664635247146468864,
      132794127254125814317056] t
  let c := eval [
      68544598543209794281995894784,
      501693852932938042523765047296,
      95812594162102752912456966144,
      -1095392043977944612848090476544,
      349712976934723267765401062400,
      629375799279099245070780536832,
      -669950388433563587044423755264,
      380530664832449235380780133504,
      -163171613470717898345016833472,
      47373276621965603885978712912,
      -6902647304730992600955852816,
      -284777351468246780749789848,
      308187484013746530843442632,
      -55115663170344948694099584,
      4572662282745416037093888,
      -154926481796480116703232] t
  refine ⟨D,?_,a,b,c,?_⟩
  · dsimp only [D]; rw [mul_assoc]; omega
  · simp only [D,a,b,c,eval,List.foldr]
    ring

def isSeed (x : ℤ) : Prop :=
  x ≡ 1 [ZMOD 27] ∨ x ≡ 2 [ZMOD 9] ∨ x ≡ 3 [ZMOD 243] ∨
  x ≡ 6 [ZMOD 81] ∨ x ≡ 12 [ZMOD 81]

private instance (x : ℤ) : Decidable (isSeed x) := by unfold isSeed; infer_instance

set_option maxHeartbeats 2000000 in
private theorem cover : ∀ i : Fin 243,
    i.val%9 ≠ 0 → i.val%9 ≠ 4 → i.val%9 ≠ 5 →
    ∃ a : Fin 27, let s : ℤ := (a.val:ℤ)-13
                  ¬3 ∣ s ∧ isSeed (i.val*s^3) := by decide +kernel

private theorem from_seed {k M s n : ℤ} (h : ∀ t, Representable (k+M*t))
    (hs : ¬3 ∣ s) (hc : n*s^3 ≡ k [ZMOD M]) : Representable n := by
  obtain ⟨t,ht⟩ := hc.symm.dvd
  obtain ⟨D,hD,hr⟩ := h t
  have he : (D*s)^3*n = D^3*(k+M*t) := by
    linear_combination D^3*ht
  refine ⟨D*s,?_,he ▸ hr⟩
  intro hd
  exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp hd).elim hD hs

theorem choose_seed (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (h9 : n%9 ≠ 0) :
    ∃ s : ℤ, ¬3 ∣ s ∧ isSeed (n*s^3) := by
  let i : Fin 243 := ⟨(n%243).toNat, by omega⟩
  have hi : (i.val : ℤ) = n%243 := by dsimp [i]; omega
  have hni : n ≡ (i.val : ℤ) [ZMOD 243] := hi ▸ (Int.mod_modEq n 243).symm
  have hm := hni.of_dvd (show (9:ℤ) ∣ 243 by decide)
  have hr : (i.val%9 : ℤ) = n%9 := hm.symm
  have h4 : n%9 ≠ 4 := fun h => hn (.inl h)
  have h5 : n%9 ≠ 5 := fun h => hn (.inr h)
  obtain ⟨a,hs,h⟩ := cover i (by omega) (by omega) (by omega)
  let s : ℤ := (a.val : ℤ)-13
  have hn' := hni.mul_right (s^3)
  refine ⟨s,hs,?_⟩
  rcases h with h|h|h|h|h
  · exact .inl ((hn'.of_dvd (by decide)).trans h)
  · exact .inr (.inl ((hn'.of_dvd (by decide)).trans h))
  · exact .inr (.inr (.inl (hn'.trans h)))
  · exact .inr (.inr (.inr (.inl ((hn'.of_dvd (by decide)).trans h))))
  · exact .inr (.inr (.inr (.inr ((hn'.of_dvd (by decide)).trans h))))

theorem of_admissible (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    Representable n := by
  by_cases h9 : n%9=0
  · obtain ⟨D,_,hD,hr⟩ := DenominatorAvoidance.avoid (n/9) 3 (by decide)
    have he : 9*(n/9)=n := by omega
    rw [he] at hr
    exact ⟨D,(show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.1 hD,hr⟩
  obtain ⟨s,hs,h⟩ := choose_seed n hn h9
  rcases h with h|h|h|h|h
  · exact from_seed seed1 hs h
  · exact from_seed seed2 hs h
  · exact from_seed seed3 hs h
  · exact from_seed seed6 hs h
  · exact from_seed seed12 hs h

private theorem unit_obstruction : ∀ d r : Fin 9, d.val%3 ≠ 0 →
    (r.val = 4 ∨ r.val = 5) →
    (d.val^3*r.val)%9=4 ∨ (d.val^3*r.val)%9=5 := by decide

/-- An admissible target has an exact rational representation with a common
denominator coprime to three. The statement includes the converse. -/
theorem criterion (n : ℤ) : Representable n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨?_,of_admissible n⟩
  rintro ⟨D,hD,hr⟩ hn
  let d : Fin 9 := ⟨(D%9).toNat,by omega⟩
  let r : Fin 9 := ⟨(n%9).toNat,by omega⟩
  have hd : (d.val:ℤ)=D%9 := by dsimp [d]; omega
  have he : (r.val:ℤ)=n%9 := by dsimp [r]; omega
  change n%9=4 ∨ n%9=5 at hn
  have hu := unit_obstruction d r (by omega) (by omega)
  have hm := ((Int.mod_modEq D 9).pow 3).mul (Int.mod_modEq n 9)
  rw [← hd,← he] at hm
  apply mod_9_of_isSumOfThreeCubes _ hr
  rcases hu with h|h
  · left; apply hm.symm.trans
    exact_mod_cast h
  · right; apply hm.symm.trans
    exact_mod_cast h

end IntegralAtThree
end ThreeCubesResearch
