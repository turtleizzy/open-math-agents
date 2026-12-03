import LowDegreePolynomialObstruction
import UniversalExactSquareDenominator
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases

namespace ThreeCubesResearch.QuarticLinearSquarePole

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def cubicCoef : Fin 4 → ℤ := ![2,-6,0,9]
private def sexticCoef : Fin 7 → ℤ := ![1,-6,0,63,-108,0,81]

theorem no_roots (h : ℚ) :
    2*h^3-6*h^2+9≠0 ∧ h^6-6*h^5+63*h^3-108*h^2+81≠0 := by
  have m3 : ∀ u v : ZMod 7, u≠0 ∨ v≠0 →
      (∑ i : Fin 4, (cubicCoef i : ZMod 7)*u^(3-i.val)*v^i.val)≠0 := by decide +revert +kernel
  have m6 : ∀ u v : ZMod 7, u≠0 ∨ v≠0 →
      (∑ i : Fin 7, (sexticCoef i : ZMod 7)*u^(6-i.val)*v^i.val)≠0 := by decide +revert +kernel
  have c:=LowDegreePolynomialObstruction.no_rat_root_of_mod_prime cubicCoef m3 h
  have s:=LowDegreePolynomialObstruction.no_rat_root_of_mod_prime sexticCoef m6 h
  constructor
  · convert c using 1; simp [Fin.sum_univ_succ,cubicCoef]; ring
  · convert s using 1; simp [Fin.sum_univ_succ,sexticCoef]; ring

def chart (s u v e : ℚ) := e^3-6*s*u*v*e+3*u*v*(s^3*u+v)

theorem quartic_elimination {d h f A B : ℚ} (hd : d≠0)
    (eqn : ∀ s : ℚ, chart s (-1/3+d*s) (1-h^3*d*s/3) (1+f*s+h*d*s^2)=s^3*(A*s+B)) : False := by
  dsimp [chart] at eqn
  have c1 : 2*d*h^3+9*d+9*f+6=0 := by
    linear_combination 3*((-49/20)*eqn 0 + 6*eqn 1 - (15/2)*eqn 2 + (20/3)*eqn 3 -
      (15/4)*eqn 4 + (6/5)*eqn 5 - (1/6)*eqn 6)
  have c2 : -(d^2*h^6+18*d^2*h^3+6*d*h^3-27*d*h+54*d-27*f^2-18*f)=0 := by
    linear_combination 9*((203/90)*eqn 0 - (87/10)*eqn 1 + (117/8)*eqn 2 -
      (127/9)*eqn 3 + (33/4)*eqn 4 - (27/10)*eqn 5 + (137/360)*eqn 6)
  have c5 : d^2*(6*d*h^4+9*f*h^2+2*h^3+9)=0 := by
    linear_combination 3*((-7/240)*eqn 0 + (1/6)*eqn 1 - (19/48)*eqn 2 +
      (1/2)*eqn 3 - (17/48)*eqn 4 + (2/15)*eqn 5 - (1/48)*eqn 6)
  have hf : f= -2*d*h^3/9-d-2/3 := by linarith
  rw [hf] at c2 c5
  have e2 : d*((h^3-9)^2*d-6*h^3+81*h-108)=0 := by linear_combination 3*c2
  have e5 : d^2*((d*h^2-1)*(2*h^3-6*h^2+9))=0 := by linear_combination -c5
  have h2:=(mul_eq_zero.mp e2).resolve_left hd
  have h5:= (mul_eq_zero.mp ((mul_eq_zero.mp e5).resolve_left (pow_ne_zero 2 hd))).resolve_right (no_roots h).1
  apply (no_roots h).2
  linear_combination h^2*h2-(h^3-9)^2*h5

theorem cubic_classification {b f A B : ℚ} (hb : b≠0)
    (eqn : ∀ s : ℚ, chart s (-1/3) (1+b*s) (1+f*s)=s^3*(A*s+B)) :
    b= -2 ∧ f= -2 ∧ A= -2/3 ∧ B=1/3 := by
  dsimp [chart] at eqn
  have e1 : -2*b+3*f+2=0 := by
    linear_combination (-25/12)*eqn 0 + 4*eqn 1-3*eqn 2+(4/3)*eqn 3-(1/4)*eqn 4
  have e2 : -b^2+2*b+3*f^2+2*f=0 := by
    linear_combination (35/24)*eqn 0-(13/3)*eqn 1+(19/4)*eqn 2-(7/3)*eqn 3+(11/24)*eqn 4
  have hf : f=(2*b-2)/3 := by linarith
  rw [hf] at e2
  have h : b*(b+2)=0 := by linear_combination 3*e2
  have h1 : b= -2 := by linarith [(mul_eq_zero.mp h).resolve_left hb]
  have h2 : f= -2 := by rw [hf,h1]; norm_num
  subst b f
  have h11:=eqn 1
  have h22:=eqn 2
  norm_num at h11 h22
  exact ⟨rfl,rfl,by linarith,by linarith⟩

theorem cubic_identity (s : ℚ) :
    (1-3*s+2*s^2-s^3/3)^3+(-1+3*s-2*s^2)^3+(s-2*s^2+s^3/3)^3 =
    s^6*(1-2*s)/3 := by ring

open UniversalExactSquareDenominator

private theorem unit_specialization (N : ℤ) (h3 : ¬3∣8*N-1) :
    ∃ x y z : ℚ, ∃ d : ℕ, x^3+y^3+z^3=9*N ∧ x.den.lcm (y.den.lcm z.den)=d^2 ∧ ¬3∣d := by
  let k:=8*N-1
  let L:=(2*k)^2
  have hk : k≠0 := by dsimp [k]; omega
  have hL : L≠0 := pow_ne_zero 2 (mul_ne_zero (by decide) hk)
  have h2k : IsCoprime k 2 := Int.isCoprime_two_right.mpr ⟨4*N-1,by dsimp [k]; ring⟩
  have h3k : IsCoprime 3 k := (show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.mpr h3
  have h24 : IsCoprime 24 k := by convert (h2k.symm.pow_left (m:=3)).mul_left h3k using 1; norm_num
  have hXk : IsCoprime (X k) k := by
    rw [show X k = 24+k*(k^2+12*k+36) by unfold X; ring]
    exact h24.add_mul_left_left _
  have hX2 : IsCoprime (X k) 2 := Int.isCoprime_two_right.mpr
    ⟨256*N^3+288*N^2+60*N-1,by dsimp [X,k]; ring⟩
  have hcop : IsCoprime (X k) L := (hX2.mul_right hXk).pow_right
  have hden : (((X k:ℤ):ℚ)/L).den=L.natAbs := by
    rw [← Rat.divInt_eq_div,Rat.den_divInt,if_neg hL,Int.isCoprime_iff_gcd_eq_one.mp hcop.symm,Nat.div_one]
  have ddiv (a : ℤ) : ((a:ℚ)/L).den ∣ L.natAbs := by
    rw [← Rat.divInt_eq_div]
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a L)
  refine ⟨(X k:ℚ)/L,(Y k:ℚ)/L,(Z k:ℚ)/L,(2*k).natAbs,?_,?_,?_⟩
  · have hL' : (L:ℚ)≠0 := by exact_mod_cast hL
    have h : X k^3+Y k^3+Z k^3=9*N*L^3 := by dsimp [X,Y,Z,L,k]; ring
    field_simp
    linear_combination (by exact_mod_cast h : (X k:ℚ)^3+(Y k:ℚ)^3+(Z k:ℚ)^3=9*(N:ℚ)*L^3)
  · rw [hden,Nat.lcm_eq_left (Nat.lcm_dvd (ddiv _) (ddiv _))]
    exact Int.natAbs_pow _ _
  · intro h
    have he : (3:ℤ)∣2*k := Int.natAbs_dvd_natAbs.mp (by simpa using h)
    exact h3 (((show Prime (3:ℤ) by norm_num).dvd_or_dvd he).resolve_left (by decide))

theorem every_multiple_nine (N : ℤ) :
    ∃ x y z : ℚ, ∃ d : ℕ, x^3+y^3+z^3=9*N ∧ x.den.lcm (y.den.lcm z.den)=d^2 ∧ ¬3∣d := by
  by_cases h : (3:ℤ)∣8*N-1
  · have h' : ¬(3:ℤ)∣8*(-N)-1 := by omega
    obtain ⟨x,y,z,d,he,hd,hp⟩:=unit_specialization (-N) h'
    exact ⟨-x,-y,-z,d,by push_cast at he; linear_combination -he,by simpa using hd,hp⟩
  · exact unit_specialization N h

private lemma vadd {a b : ℚ} (hab : padicValRat 3 a≠padicValRat 3 b) (ha : a≠0) (hb : b≠0) :
    a+b≠0 ∧ padicValRat 3 (a+b)=min (padicValRat 3 a) (padicValRat 3 b) := by
  have hh : a+b≠0 := by
    intro h
    have he : a= -b := by linarith
    exact hab (by rw [he,padicValRat.neg])
  exact ⟨hh,padicValRat.add_eq_min hh ha hb hab⟩

local notation "v₃" => padicValRat 3

theorem hard_pole {n l s : ℚ} (hn : n≠0) (hl : l≠0)
    (hN : padicValRat 3 n=0 ∨ padicValRat 3 n=1) (hs : s=(1-3*n/l^3)/2) :
    padicValRat 3 (l*(1/s-2+s/3))<0 := by
  have vtwo : v₃ 2=0 := by
    change padicValRat 3 (2:ℕ)=0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣2)]; rfl
  have vthree : v₃ 3=1 := padicValRat.self (by decide : 1<3)
  have vsix : v₃ 6=1 := by
    rw [show (6:ℚ)=2*3 by norm_num,padicValRat.mul (by norm_num) (by norm_num)]
    omega
  let c:=3*n/l^3
  have hc : c≠0 := div_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ hl)
  have vc : v₃ c=1+v₃ n-3*v₃ l := by
    dsimp only [c]
    rw [padicValRat.div (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ hl),
        padicValRat.mul (by norm_num) hn,padicValRat.pow,vthree]
    ring
  change v₃ n=0 ∨ v₃ n=1 at hN
  have vone : v₃ 1=0 := padicValRat.one
  have vnc : v₃ (-c)=v₃ c := padicValRat.neg _
  obtain ⟨hne,hh⟩ := vadd (a:=1) (b:= -c) (by omega)
    (by norm_num) (neg_ne_zero.mpr hc)
  have hs' : s=(1+ -c)/2 := by simpa only [c,sub_eq_add_neg] using hs
  have hs0 : s≠0 := hs' ▸ div_ne_zero hne (by norm_num)
  have vs : v₃ s=min 0 (1+v₃ n-3*v₃ l) := by
    rw [hs',padicValRat.div hne (by norm_num),hh]
    rw [vone,vnc,vc,vtwo,sub_zero]
  have vh : v₃ s≤0 := vs ▸ min_le_left _ _
  have vss : v₃ (s^2)=2*v₃ s := by rw [padicValRat.pow]; rfl
  have vns : v₃ (-(6*s))=1+v₃ s := by rw [padicValRat.neg,padicValRat.mul (by norm_num) hs0,vsix]
  obtain ⟨h1,w1⟩:=vadd (a:=s^2) (b:= -(6*s)) (by omega)
    (pow_ne_zero _ hs0) (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hs0))
  let q:=s^2+ -(6*s)
  have wq : v₃ q=2*v₃ s := by change v₃ q=min (v₃ (s^2)) (v₃ (-(6*s))) at w1; omega
  obtain ⟨h2,w2⟩:=vadd (a:=q) (b:=3) (by omega) h1 (by norm_num)
  have wq2 : v₃ (q+3)=2*v₃ s := by change v₃ (q+3)=min (v₃ q) (v₃ 3) at w2; omega
  have wz : 1/s-2+s/3=(q+3)/(3*s) := by dsimp [q]; field_simp; ring
  rw [wz,padicValRat.mul hl (div_ne_zero h2 (mul_ne_zero (by norm_num) hs0)),
    padicValRat.div h2 (mul_ne_zero (by norm_num) hs0),padicValRat.mul (by norm_num) hs0]
  change v₃ l+(v₃ (q+3)-(v₃ 3+v₃ s))<0
  omega

#print axioms hard_pole
#print axioms every_multiple_nine
#print axioms no_roots
#print axioms quartic_elimination
#print axioms cubic_classification
#print axioms cubic_identity
end ThreeCubesResearch.QuarticLinearSquarePole
