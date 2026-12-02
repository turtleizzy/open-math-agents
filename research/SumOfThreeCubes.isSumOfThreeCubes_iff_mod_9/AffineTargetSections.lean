import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-! The two rational Mordell equations governing a third coordinate that
is affine linear in the target, and the integrality of the resulting lines. -/
namespace ThreeCubesResearch.AffineTargetSections
open Polynomial

theorem minus_curve {x v : ℚ} (eq : v^2=4*x^3-27) : x=3 ∧ (v=9 ∨ v= -9) := by
  have nx : x≠0 := by rintro rfl; nlinarith [sq_nonneg v]
  let a := (9+v)/(6*x)
  let b := (9-v)/(6*x)
  have cubes : a^3+b^3=1^3 := by
    dsimp [a,b]; field_simp; linear_combination 54*eq
  have ab : a=0 ∨ b=0 := by
    by_contra! hn
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b 1 hn.1 hn.2 one_ne_zero cubes
  have signs : v=9 ∨ v= -9 := by
    rcases ab with h|h
    · right; have h' := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (by norm_num) nx); linarith
    · left; have h' := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (by norm_num) nx); linarith
  refine ⟨?_,signs⟩
  rcases signs with h|h <;> rw [h] at eq <;> nlinarith [sq_nonneg (x+3/2)]

private theorem cubic_no_root (x : ℚ) : x^3-3*x^2+1≠0 := by
  intro eq
  let P : ℤ[X] := X^3-C 3*X^2+1
  have mon : P.Monic := by dsimp [P]; monicity!
  have root : aeval x P=0 := by simpa [P,aeval_def] using eq
  obtain ⟨z,hz,div⟩ := exists_integer_of_is_root_of_monic mon root
  have dz : z∣1 := by simpa [P] using div
  have zi : z=1 ∨ z= -1 := by simpa [Int.isUnit_iff] using (isUnit_of_dvd_one dz)
  rcases zi with rfl|rfl <;> norm_num [hz] at eq

theorem plus_curve {x v : ℚ} (eq : v^2=4*x^3+1) : x=0 := by
  by_contra nx
  let X := (x^3+1)/x^2
  let Y := v*(x^3-2)/x^3
  have e : Y^2=4*X^3-27 := by
    dsimp [X,Y]
    field_simp
    linear_combination (x^3-2)^2*eq
  have h := (minus_curve e).1
  change (x^3+1)/x^2=3 at h
  exact cubic_no_root x (by linear_combination (div_eq_iff (pow_ne_zero _ nx)).mp h)

/-- Classification of the nonconstant linear slopes once the binary cubic
Jacobian lies in the isogeny class of the Fermat cubic. -/
theorem classify {c b r : ℚ} (hc : c≠0) (hr : r≠0)
    (dis : 4*c^3-27*b^2= -27*r^6 ∨ 4*c^3-27*b^2=729*r^6) :
    c=9*r^2 ∧ (b=9*r^3 ∨ b= -9*r^3) := by
  let x := c/(3*r^2)
  let v := b/r^3
  rcases dis with h|h
  · have e : v^2=4*x^3+1 := by
      dsimp [v,x]; field_simp; linear_combination -h
    exact False.elim (hc ((div_eq_zero_iff.mp (plus_curve e)).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hr))))
  · have e : v^2=4*x^3-27 := by
      dsimp [v,x]; field_simp; linear_combination -h
    obtain ⟨hx,hv⟩ := minus_curve e
    refine ⟨by linear_combination (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hr))).mp hx,?_⟩
    rcases hv with h|h
    · exact Or.inl ((div_eq_iff (pow_ne_zero _ hr)).mp h)
    · exact Or.inr ((div_eq_iff (pow_ne_zero _ hr)).mp h)

/-- The line parameter itself is integral at every integral specialization.
In particular only multiples of nine have an integral third coordinate on
one of these lines. -/
theorem integral_line {n z : ℤ} {r : ℚ} (eq : (n:ℚ)=9*r^2*((z:ℚ)-r)) :
    ∃ a : ℤ, r=(a:ℚ) ∧ n=9*a^2*(z-a) := by
  let P : ℤ[X] := X^3-C (3*z)*X^2+C (3*n)
  have mon : P.Monic := by dsimp [P]; monicity!
  have root : aeval (3*r) P=0 := by
    simp [P,map_ofNat]; linear_combination 3*eq
  obtain ⟨k,hk,_⟩ := exists_integer_of_is_root_of_monic mon root
  change 3*r=(k:ℚ) at hk
  have kk : (k:ℚ)^3-3*z*k^2+3*n=0 := by rw [←hk]; linear_combination 3*eq
  have ki : k^3-3*z*k^2+3*n=0 := by exact_mod_cast kk
  have d : (3:ℤ)∣k^3 := ⟨z*k^2-n,by linear_combination ki⟩
  obtain ⟨a,ha⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow d
  have rA : r=(a:ℚ) := by rw [ha] at hk; push_cast at hk; linarith
  refine ⟨a,rA,?_⟩
  rw [rA] at eq
  exact_mod_cast eq

/-- Richmond's section realizes every permissible line. -/
theorem richmond (u r : ℚ) :
    let D := u^2-u+1
    (r*(3*u-1-u^3)/D)^3+(3*r*u*(1-u)/D)^3+(r*(1+u))^3=9*r^3*u := by
  have hn : u^2-u+1≠0 := by nlinarith [sq_nonneg (u-1/2)]
  dsimp only
  generalize hD : u^2-u+1 = D at *
  simp only [div_pow]
  field_simp [hn]
  rw [←hD]
  ring

/-- For a primitive pair of line parameters, the two affine numerators have
full common clearing denominator D/gcd(D,3). -/
theorem numerator_test (R K g : ℤ) (cop : IsCoprime R K) :
    let D := K^2-K*R+R^2
    (D∣g*(3*K*R^2-R^3-K^3) ∧ D∣3*g*R*K*(R-K)) ↔ D∣3*g := by
  let D := K^2-K*R+R^2
  change (_ ∧ _) ↔ D∣3*g
  have rD : IsCoprime R D := by
    rw [show D=K^2+R*(R-K) by dsimp [D]; ring]
    exact (show IsCoprime R (K^2) from cop.pow_right).add_mul_left_right (R-K)
  have kD : IsCoprime K D := by
    rw [show D=R^2+K*(K-R) by dsimp [D]; ring]
    exact (show IsCoprime K (R^2) from cop.symm.pow_right).add_mul_left_right (K-R)
  have dif : IsCoprime (R-K) K := by
    rw [show R-K=R+K*(-1) by ring]
    exact cop.add_mul_left_left (-1)
  have dD : IsCoprime (R-K) D := by
    rw [show D=K^2+(R-K)*R by dsimp [D]; ring]
    exact (show IsCoprime (R-K) (K^2) from dif.pow_right).add_mul_left_right R
  have cc := ((rD.symm.mul_right kD.symm).mul_right dD.symm)
  constructor
  · rintro ⟨_,h⟩
    apply cc.dvd_of_dvd_mul_right
    rw [show 3*g*(R*K*(R-K))=3*g*R*K*(R-K) by ring]
    exact h
  · rintro ⟨t,ht⟩
    refine ⟨⟨t*K*R^2-g*(R+K),?_⟩,⟨t*R*K*(R-K),?_⟩⟩
    · dsimp [D] at ht ⊢
      linear_combination K*R^2*ht
    · linear_combination R*K*(R-K)*ht

/-- Every prime of the primitive denominator away from three is a prime of
good reduction of the normalized Fermat fiber. -/
theorem good_prime {q R K : ℤ} (pq : Prime q) (q3 : ¬q∣3) (cop : IsCoprime R K)
    (div : q∣K^2-K*R+R^2) : ¬q∣9*R^2*K-(R+K)^3 := by
  let M := 9*R^2*K-(R+K)^3
  have r : ¬q∣R := by
    intro ra
    have hs : q∣K^2 := by
      obtain ⟨a,ha⟩ := ra
      obtain ⟨b,hb⟩ := div
      exact ⟨b+a*K-a*R,by linear_combination hb+(K-R)*ha⟩
    exact pq.not_isUnit (cop.isUnit_of_dvd' ra (pq.dvd_of_dvd_pow hs))
  have k : ¬q∣K := by
    intro ka
    obtain ⟨a,ha⟩ := ka
    obtain ⟨b,hb⟩ := div
    apply r
    apply pq.dvd_of_dvd_pow (n:=2)
    exact ⟨b-a*K+a*R,by linear_combination hb+(R-K)*ha⟩
  intro dv
  obtain ⟨b,hb⟩ := div
  obtain ⟨s,hs⟩ := dv
  have tmp : q∣3*R*K*(2*R-K) := ⟨s+(R+K)*b,by linear_combination hs+(R+K)*hb⟩
  have nrk : ¬q∣3*R*K := fun f => (pq.dvd_mul.mp f).elim (fun t => (pq.dvd_mul.mp t).elim q3 r) k
  have qf := (pq.dvd_mul.mp tmp).resolve_left nrk
  obtain ⟨a,ha⟩ := qf
  have e : q∣3*K^2 := ⟨4*b-a*(2*R-K),by linear_combination 4*hb-(2*R-K)*ha⟩
  exact (pq.dvd_mul.mp e).elim q3 (fun t => k (pq.dvd_of_dvd_pow t))

/-- No squarefree H1 core occurs among the specializations in the
numerator test. This is a limitation of the universal affine sections. -/
theorem squarefree_core {m R K : ℤ} {g : ℕ} (sf : Squarefree m) (hg : 0<g)
    (hr : R≠0) (hk : K≠0) (eq : 3*m=(g:ℤ)^3*R^2*K)
    (den : K^2-K*R+R^2∣3*(g:ℤ)) : False := by
  have ng : g=1 := by
    by_contra ne
    obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd ne
    have pi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have forbid : ¬(p:ℤ)^2∣m := fun h => pi.not_isUnit (sf _ (by simpa [pow_two] using h))
    have pg' : (p:ℤ)∣(g:ℤ) := by exact_mod_cast pg
    have div : (p:ℤ)^3 ∣ 3*m := by
      rw [eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pg' 3) _) _
    by_cases three : p=3
    · subst p
      obtain ⟨j,hj⟩ := div
      apply forbid
      exact ⟨j,by norm_num at hj ⊢; omega⟩
    · have q : ¬(p:ℤ)∣3 := by
        intro h
        have pn : p∣3 := by exact_mod_cast h
        exact three ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp pn)
      have c : IsCoprime ((p:ℤ)^3) 3 := (pi.coprime_iff_not_dvd.mpr q).pow_left
      exact forbid ((pow_dvd_pow (p:ℤ) (by decide : 2≤3)).trans (c.dvd_of_dvd_mul_left div))
  subst g
  simp only [Nat.cast_one,one_pow,one_mul,mul_one] at eq den
  have le := Int.le_of_dvd (by decide : (0:ℤ)<3) den
  have rsmall : -2≤R ∧ R≤2 := by constructor <;> nlinarith [sq_nonneg (R-2*K)]
  have ksmall : -2≤K ∧ K≤2 := by constructor <;> nlinarith [sq_nonneg (K-2*R)]
  have p3 : Prime (3:ℤ) := by norm_num
  have a : ¬(3:ℤ)∣R := by omega
  have b : ¬(3:ℤ)∣K := by omega
  exact (p3.dvd_mul.mp (show (3:ℤ)∣R^2*K from ⟨m,eq.symm⟩)).elim
    (fun h => a (p3.dvd_of_dvd_pow h)) b

#print axioms squarefree_core

#print axioms numerator_test
#print axioms good_prime

#print axioms minus_curve
#print axioms plus_curve
#print axioms classify
#print axioms integral_line
#print axioms richmond
end ThreeCubesResearch.AffineTargetSections
