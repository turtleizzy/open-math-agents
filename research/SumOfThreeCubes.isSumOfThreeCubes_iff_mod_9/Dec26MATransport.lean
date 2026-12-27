import Dec26MANormPell
import CubicGapPell
import PrimeDirectionPairContent

/-! Every nonzero residual can be multiplied by an arbitrarily large
primitive, split-only norm in any prescribed identity congruence class.
The new third coordinate remains integral. -/
namespace ThreeCubesResearch.NormPell
open EisensteinResidual NormDivision QuadraticAlgebra

private def rem (a P : ℤ) := 9*a^2-27*a*P+27*P^2+1
private def slope (a P : ℤ) := 27*a*P-54*P^2+1
private def disc (a P : ℤ) := 243*a^2*P^2-54*a*P+216*P^2-1

private theorem disc_pos {a P : ℤ} (hp : P≠0) : 0<disc a P := by
  have p : 1 ≤ P^2 := by have := sq_pos_of_ne_zero hp; omega
  unfold disc
  nlinarith only [p,sq_nonneg (9*a*P-1)]

private theorem disc_nonsquare (a P : ℤ) : ¬IsSquare (3*disc a P) := by
  rintro ⟨x,e⟩
  have d : (3:ℤ)∣x^2 := ⟨disc a P, by rw [e];ring⟩
  obtain ⟨y,rfl⟩ := Int.prime_three.dvd_of_dvd_pow d
  have h : disc a P = 3*y^2 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    rw [e];ring
  unfold disc at h
  ring_nf at h
  omega

private theorem special {n a P : ℤ} (hp : P=n-a^3) (hn : P≠0) :
    ∃ b : ℤ, a-b≠0 ∧ n-b^3≠0 ∧ 0<3*radicand n a b ∧
      ¬IsSquare (3*radicand n a b) ∧
      obstruction P (n-b^3) (tangent n a b) (radicand n a b) ≠ 0 := by
  let b := a-3*P
  have ne : n=P+a^3 := by omega
  have er : n-b^3=P*rem a P := by unfold b rem;rw [ne];ring
  have et : tangent n a b=P*slope a P := by unfold b tangent slope;rw [ne];ring
  have ed : radicand n a b=disc a P*P^2 := by
    unfold radicand;rw [er,et];unfold b disc rem slope;ring
  have rp : 0<rem a P := by
    unfold rem
    nlinarith only [sq_nonneg (2*a-3*P),sq_nonneg P]
  have ng : obstruction 1 (rem a P) (slope a P) (disc a P) ≠ 0 := by
    intro e
    unfold obstruction rem slope disc at e
    ring_nf at e
    omega
  refine ⟨b,by unfold b;omega,by rw [er];exact mul_ne_zero hn rp.ne',?_,?_,?_⟩
  · rw [ed]
    have := disc_pos (a:=a) hn
    positivity
  · rw [ed,←mul_assoc]
    exact CubicGapPell.nonsquare_mul_square (disc_nonsquare a P) hn
  · rw [er,et,ed, show obstruction P (P*rem a P) (P*slope a P) (disc a P*P^2) =
        P^3*obstruction 1 (rem a P) (slope a P) (disc a P) by unfold obstruction;ring]
    exact mul_ne_zero (pow_ne_zero _ hn) ng

private theorem split {A B : ℤ} (ab : IsCoprime A B)
    (co : IsCoprime (A^2+3*B^2) 6) {p : ℕ} (hp : p.Prime)
    (hn : (p:ℤ) ∣ A^2+3*B^2) : p%3=1 := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have h6 : ¬(p:ℤ) ∣ 6 :=
    fun h => pr.not_isUnit ((co.of_isCoprime_of_dvd_left hn).isUnit_of_dvd h)
  have h0 : p%3≠0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero e)
    subst p
    exact h6 (by decide)
  by_contra bad
  have h2 : p%3=2 := by omega
  have d : (p:ℤ)∣(2*B)^2 := by
    have q : (p:ℤ)^1 ∣ InertResidualFactors.Q (A+B) (2*B) := by
      unfold InertResidualFactors.Q
      rw [pow_one, show (A+B)^2-(A+B)*(2*B)+(2*B)^2=A^2+3*B^2 by ring]
      exact hn
    simpa using PrimeDirectionPairContent.inert_norm hp h2 (A+B) (2*B) 1 q
  have db : (p:ℤ)∣B := (pr.dvd_or_dvd (pr.dvd_of_dvd_pow d)).resolve_left
    (fun h => h6 (dvd_trans h (by decide : (2:ℤ)∣6)))
  have da : (p:ℤ)∣A := pr.dvd_of_dvd_pow (n:=2)
    ((dvd_add_left (dvd_mul_of_dvd_right (dvd_pow db (by decide : (2:ℕ)≠0)) 3)).mp hn)
  exact pr.not_isUnit ((ab.of_isCoprime_of_dvd_left da).isUnit_of_dvd db)

private theorem near_one {M A B : ℤ} (hA : M∣A-1) (hB : M∣B) :
    IsCoprime (A^2+3*B^2) M := by
  obtain ⟨r,hr⟩ := hA
  obtain ⟨t,ht⟩ := hB
  refine ⟨1,-(A+1)*r-3*B*t,?_⟩
  linear_combination (A+1)*hr+3*B*ht

theorem transport {n a M : ℤ} (hn : n-a^3≠0) (hm : 0<M) (H : ℤ) :
    ∃ z A B : ℤ, H < |z| ∧ M∣z-a ∧ M∣A-1 ∧ M∣B ∧ IsCoprime A B ∧
      n-z^3=(n-a^3)*(A^2+3*B^2) ∧ 1<A^2+3*B^2 ∧
      IsCoprime (A^2+3*B^2) (6*M*(n-a^3)) ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣A^2+3*B^2 → p%3=1 := by
  obtain ⟨b,hb,hr,hd,ns,hg⟩ := special rfl hn
  let G := obstruction (n-a^3) (n-b^3) (tangent n a b) (radicand n a b)
  let m := 6*M*(n-a^3)
  have mn : m≠0 := mul_ne_zero (by positivity) hn
  have mp : 0 < |m*G| := abs_pos.mpr (mul_ne_zero mn hg)
  obtain ⟨U,V,eq,hv,vp,_,mu,mv⟩ := CubicGapPell.large_solution hd ns mp (|H|+|a|+1)
  have hm' : M∣m := dvd_mul_of_dvd_left (dvd_mul_left M 6) _
  have h6 : (6:ℤ)∣m := dvd_mul_of_dvd_left (dvd_mul_right 6 M) _
  have vm : m∣V := dvd_trans (dvd_mul_right m G) ((abs_dvd _ _).mp mv)
  have vg : G∣V := dvd_trans (dvd_mul_left G m) ((abs_dvd _ _).mp mv)
  have um : m∣U-1 := dvd_trans (dvd_mul_right m G) ((abs_dvd _ _).mp mu)
  let K := 1-4*3*(n-a^3)*(n-b^3)*V^2
  let z := b+(a-b)*K
  let A := U*K
  let B := V*(2*(n-b^3)+K*tangent n a b)
  have vs : V∣z-a := ⟨-12*(a-b)*(n-a^3)*(n-b^3)*V,by unfold z K;ring⟩
  have hnz : z-a≠0 := by
    rw [show z-a= -12*(a-b)*(n-a^3)*(n-b^3)*V^2 by unfold z K;ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hb) hn) hr)
      (pow_ne_zero _ vp.ne')
  have lz := Int.le_of_dvd (abs_pos.mpr hnz) ((dvd_abs _ _).mpr vs)
  have lu : U^2=1+3*radicand n a b*V^2 := by omega
  have am : m∣A-1 := by
    rw [show A-1=(U-1)+V*(-12*U*(n-a^3)*(n-b^3)*V) by unfold A K;ring]
    exact dvd_add um (dvd_mul_of_dvd_left vm _)
  have bm : m∣B := dvd_mul_of_dvd_left vm _
  have cp : IsCoprime A B := primitive lu rfl rfl rfl vg
  have co := near_one am bm
  refine ⟨z,A,B,by linarith only [hv,lz,le_abs_self H,abs_sub z a],dvd_trans hm' (dvd_trans vm vs),dvd_trans hm' am,
    dvd_trans hm' bm,cp,norm_pell lu rfl,?_,co,fun _ h => split cp
      (co.of_isCoprime_of_dvd_right h6) h⟩
  have vk : V∣K-1 := ⟨-12*(n-a^3)*(n-b^3)*V,by unfold K;ring⟩
  have kn : K≠0 := by
    intro e
    rw [e] at vk
    have := Int.le_of_dvd (by decide : 0 < |(0:ℤ)-1|) ((dvd_abs _ _).mpr vk)
    norm_num at this
    linarith only [this,hv,abs_nonneg H,abs_nonneg a]
  have k1 : 1≤K^2 := by have := sq_pos_of_ne_zero kn;omega
  have u1 : 1<U^2 := by
    have := mul_pos hd (sq_pos_of_pos vp)
    omega
  unfold A
  rw [mul_pow]
  nlinarith only [sq_nonneg B,u1,mul_le_mul_of_nonneg_left k1 (sq_nonneg U)]

theorem core_unbounded {n a m M : ℤ} (hn : n-a^3≠0) (hc : Core (n-a^3) m)
    (hm : 0<M) (H : ℤ) : ∃ z : ℤ, H < |z| ∧ M∣z-a ∧ Core (n-z^3) m := by
  obtain ⟨red,C,eq⟩ := hc
  obtain ⟨z,A,B,hh,ha,_,_,_,he,_⟩ := transport hn hm H
  refine ⟨z,hh,ha,red,C*phase A B,?_⟩
  rw [he,eq,map_mul,norm_phase];ring

#print axioms transport
#print axioms core_unbounded

end ThreeCubesResearch.NormPell
