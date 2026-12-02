import ResidueCubeGap

/-! Prime-power denominators on a fixed affine Fermat slice. -/
namespace ThreeCubesResearch.PrimePowerCoordinateSlice
open SumOfThreeCubes

abbrev quad (x y : ℤ) := x^2-x*y+y^2

theorem split {p e : ℕ} (hp : p.Prime) (h3 : 3<p) {x y M : ℤ}
    (unit : ¬(p:ℤ)∣x) (eq : x^3+y^3=((p:ℤ)^e)^3*M) :
    (∃ d : ℤ, x+y=((p:ℤ)^e)^3*d ∧ M=d*quad x y) ∨
    (∃ k : ℤ, quad x y=((p:ℤ)^e)^3*k ∧ M=(x+y)*k ∧
      3*(x-y)^2=4*k*((p:ℤ)^e)^3-(x+y)^2) := by
  let P : ℤ := (p:ℤ)^e
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have p0 : P≠0 := pow_ne_zero _ pi.ne_zero
  have dv : P^3∣(x+y)*quad x y := ⟨M,by dsimp [P,quad]; linear_combination eq⟩
  by_cases line : (p:ℤ)∣x+y
  · have normunit : ¬(p:ℤ)∣quad x y := by
      intro bad
      obtain ⟨b,hb⟩ := bad
      obtain ⟨a,ha⟩ := line
      have d3 : (p:ℤ)∣3*x^2 := ⟨b-a*(y-2*x),by dsimp [quad] at hb; linear_combination hb-(y-2*x)*ha⟩
      rcases pi.dvd_mul.mp d3 with three|sq
      · have d : p∣3 := by exact_mod_cast three
        exact (Nat.le_of_dvd (by decide : 0<3) d).not_gt h3
      · exact unit (pi.dvd_of_dvd_pow sq)
    obtain ⟨d,hd⟩ := ((pi.coprime_iff_not_dvd.mpr normunit).pow_left (m:=e)).pow_left.dvd_of_dvd_mul_right dv
    left
    refine ⟨d,hd,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 p0)
    change x+y=P^3*d at hd
    change x^3+y^3=P^3*M at eq
    dsimp [quad]
    linear_combination -eq+(x^2-x*y+y^2)*hd
  · obtain ⟨k,hk⟩ := ((pi.coprime_iff_not_dvd.mpr line).pow_left (m:=e)).pow_left.dvd_of_dvd_mul_left dv
    right
    refine ⟨k,hk,?_,?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 p0)
      change quad x y=P^3*k at hk
      change x^3+y^3=P^3*M at eq
      dsimp [quad] at hk
      linear_combination -eq+(x+y)*hk
    · dsimp [quad] at hk
      linear_combination 4*hk

/-- If one coordinate divides out completely, every nonintegral noncube
endpoint has a large affine height. The hypothesis on the remaining two
coordinates is independent of the size of the third integral coordinate. -/
theorem height_test {p e : ℕ} (hp : p.Prime) (h3 : 3<p) {x y w n : ℤ} (unit : ¬(p:ℤ)∣x)
    (eq : x^3+y^3+(((p:ℤ)^e)*w)^3=((p:ℤ)^e)^3*n)
    (lineSmall : (x+y).natAbs<(p^e)^3) (normSmall : (quad x y).natAbs<(p^e)^3) :
    IsSumOfThreeCubes n := by
  have p0 : ((p:ℤ)^e)^3≠0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have pair : x^3+y^3=((p:ℤ)^e)^3*(n-w^3) := by linear_combination eq
  rcases split hp h3 unit pair with ⟨d,hd,_⟩|⟨k,hk,_⟩
  · by_cases xd : x+y=0
    · refine ⟨0,0,w,?_⟩
      apply mul_left_cancel₀ p0
      rw [show x= -y by omega] at pair
      linear_combination -pair
    · have dn : ((p:ℤ)^e)^3∣x+y := ⟨d,hd⟩
      have ge := Nat.le_of_dvd (Int.natAbs_pos.mpr xd) (Int.natAbs_dvd_natAbs.mpr dn)
      exact (lineSmall.not_ge (by simpa using ge)).elim
  · have pos : quad x y≠0 := by
      intro zero
      have x0 : x=0 := sq_eq_zero_iff.mp (by dsimp [quad] at zero; nlinarith [sq_nonneg (x-2*y),sq_nonneg x])
      exact unit (x0 ▸ dvd_zero _)
    have dn : ((p:ℤ)^e)^3∣quad x y := ⟨k,hk⟩
    have ge := Nat.le_of_dvd (Int.natAbs_pos.mpr pos) (Int.natAbs_dvd_natAbs.mpr dn)
    exact (normSmall.not_ge (by simpa using ge)).elim

theorem mordell_or_small {p e : ℕ} (hp : p.Prime) (h3 : 3<p) {x y M : ℤ}
    (unit : ¬(p:ℤ)∣x) (nz : M≠0) (eq : x^3+y^3=((p:ℤ)^e)^3*M) :
    ((p:ℤ)^e)^6 ≤ 4*|M| ∨
    ∃ U V : ℤ, 12*(p:ℤ)^e ≤ U ∧ ((p:ℤ)^e)∣U ∧ V^2=U^3-432*M^2 := by
  let P : ℤ := (p:ℤ)^e
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have pos : 0<P := pow_pos pp _
  have vpos : 0<quad x y := by
    have xn : x≠0 := fun z => unit (z ▸ dvd_zero _)
    dsimp [quad]; nlinarith [sq_pos_of_ne_zero xn,sq_nonneg (x-2*y)]
  rcases split hp h3 unit eq with ⟨d,hd,hm⟩|⟨k,hk,hm,he⟩
  · left
    have dn : d≠0 := fun h => nz (by simpa [h] using hm)
    have d1 : 1 ≤ |d| := by have := abs_pos.mpr dn; omega
    have qle : quad x y ≤ |M| := by
      rw [hm,abs_mul,abs_of_pos vpos]
      simpa using mul_le_mul_of_nonneg_right d1 vpos.le
    have dsq : 1≤d^2 := by nlinarith [sq_abs d,mul_le_mul d1 d1 (by decide : (0:ℤ)≤1) (abs_nonneg d)]
    change P^6≤4*|M|
    change x+y=P^3*d at hd
    calc
      P^6 ≤ P^6*d^2 := by simpa using mul_le_mul_of_nonneg_left dsq (pow_nonneg pos.le 6)
      _ = (x+y)^2 := by rw [hd];ring
      _ ≤ 4*quad x y := by dsimp [quad];nlinarith [sq_nonneg (x-y)]
      _ ≤ 4*|M| := by linarith
  · right
    change quad x y=P^3*k at hk
    have kp : 0<k := pos_of_mul_pos_right (hk ▸ vpos) (pow_nonneg pos.le 3)
    refine ⟨12*k*P,36*k*(x-y),?_,⟨12*k,by ring⟩,?_⟩
    · change 12*P≤12*k*P
      have k1 : 1≤k := by omega
      nlinarith [mul_le_mul_of_nonneg_right k1 pos.le]
    · change 3*(x-y)^2=4*k*P^3-(x+y)^2 at he
      rw [hm]
      linear_combination 432*k^2*he

#print axioms mordell_or_small
#print axioms split
#print axioms height_test
end ThreeCubesResearch.PrimePowerCoordinateSlice
