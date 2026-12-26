import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The normalized cubic for general prime cofactors, and transfer of
simultaneous exact denominator and primitivity data to every prime value. -/
namespace ThreeCubesResearch.Dec26Endpoint63Cofactors

def form (N h c t s : ℤ) : ℤ :=
  N^2*t^3 + 3*N*h*t^2*s + 3*h^2*t*s^2 + c*s^3

theorem normalized {N h A c : ℤ} (hc : h^3+A=N*c) (t s : ℤ) :
    N*form N h c t s = (N*t+h*s)^3 + A*s^3 := by
  unfold form
  linear_combination -s^3*hc

theorem endpoints {N h c : ℤ} (hc : IsCoprime N c) :
    IsCoprime (form N h c 1 0) (form N h c 0 1) := by
  simpa [form] using (hc.pow_left (m:=2))

theorem three_choices : ∀ u : ZMod 9, u ≠ 4 → u ≠ 5 →
    ∃ e a b : ZMod 9, (e=1 ∨ e= -1) ∧ (a=1 ∨ a=2) ∧ (b=1 ∨ b= -1) ∧
      u=e+a*b := by decide +kernel

theorem unit_choice {K : Type*} [Field K] (ht : (2 : K) ≠ 0) (x : K) :
    ∃ y : K, (y=1 ∨ y= -1) ∧ x-y^3 ≠ 0 := by
  by_cases h : x=1
  · refine ⟨-1, Or.inr rfl,?_⟩
    rw [h,show (1:K)-(-1)^3 = 2 by ring]
    exact ht
  · exact ⟨1,Or.inl rfl,by simpa only [one_pow,sub_ne_zero] using h⟩

theorem auxiliary (l : ℤ) :
    1+(l-1)^3 = l*(3+l*(l-3)) := by ring

theorem prime_square {q p m : ℤ} (hq : Prime q) (hp : Prime p)
    (h : q^2 ∣ p*m) : q ∣ m := by
  by_contra hqm
  have hqp := (hq.dvd_or_dvd
    ((dvd_pow_self q (by decide : 2 ≠ 0)).trans h)).resolve_right hqm
  obtain ⟨r,hr⟩ := hqp
  have hru := (hp.irreducible.isUnit_or_isUnit hr).resolve_left hq.not_isUnit
  obtain ⟨k,hk⟩ := h
  rw [hr,pow_two,mul_assoc,mul_assoc] at hk
  have hqrm : q ∣ r*m := ⟨k,mul_left_cancel₀ hq.ne_zero hk⟩
  exact hq.not_isUnit (isUnit_of_dvd_unit ((hq.dvd_or_dvd hqrm).resolve_right hqm) hru)

theorem square_of_cube {q x : ℤ} (hx : q ∣ x) : q^2 ∣ x^3 := by
  exact (pow_dvd_pow_of_dvd hx 2).trans (pow_dvd_pow x (by decide : 2≤3))

/-- No cube-free assumption on the fixed part N. -/
theorem primitive {N p d x y z R : ℤ} (hp : Prime p) (hd : d ∣ R)
    (hx : IsCoprime R x)
    (hz : ∀ q : ℤ, Prime q → q ∣ N → ¬q ∣ R → ¬q ∣ z)
    (he : x^3+y^3+(d*z)^3=N*p*d^3) :
    ∀ q : ℤ, Prime q → q ∣ x → q ∣ y → ¬q ∣ d*z := by
  intro q hq hqx hqy hqz
  have hqr : ¬q ∣ R := fun h => hq.not_isUnit (hx.isUnit_of_dvd' h hqx)
  have hqd : ¬q ∣ d := fun h => hqr (h.trans hd)
  have hqp : q^2 ∣ p*(N*d^3) := by
    rw [show p*(N*d^3)=N*p*d^3 by ring,← he]
    exact dvd_add (dvd_add (square_of_cube hqx) (square_of_cube hqy)) (square_of_cube hqz)
  have hqn := (hq.dvd_or_dvd (prime_square hq hp hqp)).resolve_right
    (fun h => hqd (hq.dvd_of_dvd_pow h))
  exact hz q hq hqn hqr ((hq.dvd_or_dvd hqz).resolve_left hqd)

/-- Every positive pair with the given local unit conditions above the
residual gives a primitive mark of the indicated denominator. -/
theorem transfer {N h A c R t s : ℤ}
    (hc : h^3+A=N*c) (hp : Prime (form N h c t s))
    (hs : 0<s) (hsu : IsCoprime (N*R) s)
    (hh : ∀ q : ℤ, Prime q → q ∣ N → ¬q ∣ R → ¬q ∣ h) :
    ∀ d x y : ℤ, d ∣ R → 0<x → 0<y → x^3+y^3=A*d^3 →
    IsCoprime R x → IsCoprime R y →
    let z := N*t+h*s
    let u := s*x
    let v := s*y
    0<u ∧ 0<v ∧ u^3+v^3+(d*z)^3=N*form N h c t s*d^3 ∧
    (∀ e : ℤ, d ∣ e*u ↔ d ∣ e) ∧ (∀ e : ℤ, d ∣ e*v ↔ d ∣ e) ∧
    (∀ q : ℤ, Prime q → q ∣ u → q ∣ v → ¬q ∣ d*z) := by
  intro d x y hd hxp hyp hA hx hy
  dsimp only
  have hu : IsCoprime R s := hsu.of_isCoprime_of_dvd_left (dvd_mul_left R N)
  have hxd := (hu.mul_right hx).of_isCoprime_of_dvd_left hd
  have hyd := (hu.mul_right hy).of_isCoprime_of_dvd_left hd
  have he : (s*x)^3+(s*y)^3+(d*(N*t+h*s))^3=N*form N h c t s*d^3 := by
    rw [normalized hc]
    linear_combination s^3*hA
  refine ⟨mul_pos hs hxp,mul_pos hs hyp,he,?_,?_,
    primitive hp hd (hu.mul_right hx) ?_ he⟩
  · exact fun e => ⟨hxd.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
  · exact fun e => ⟨hyd.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩
  · intro q hq hqn hqr
    rw [dvd_add_right (dvd_mul_of_dvd_left hqn t)]
    exact hq.not_dvd_mul (hh q hq hqn hqr)
      (fun ds => hq.not_isUnit (hsu.isUnit_of_dvd' (dvd_mul_of_dvd_left hqn _) ds))

end ThreeCubesResearch.Dec26Endpoint63Cofactors

#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.normalized
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.endpoints
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.three_choices
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.unit_choice
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.auxiliary
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.prime_square
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.primitive
#print axioms ThreeCubesResearch.Dec26Endpoint63Cofactors.transfer
