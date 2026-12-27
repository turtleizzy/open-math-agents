import Dec27MxNorms

/-! Fixed frames with independently large inert and split factors. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {n m L b u p R : ℤ}

def Compatible (n b p R : ℤ) : Prop :=
  0 < R ∧ Splitting n R ∧ IsCoprime p (b*R) ∧ IsCoprime (b*n) R ∧
    (∃ A C : ℤ, IsCoprime A C ∧ R=A^2-A*C+C^2) ∧
    All n (b*R*p) ∧ Reachable n (b*R*p)

theorem Supply.extend (s : Supply n m L b u) (B : ℤ) :
    ∃ p : ℤ, Inert p ∧ B < |p| ∧ ∀ H : ℤ, ∃ R : ℤ,
      H < R ∧ 3*p^2 < 16 * |b*R| ∧ Compatible n b p R := by
  have d2 : 2∣ |L| := (dvd_abs _ _).mpr (s.two.trans s.base)
  have d3 : 3∣ |L| := (dvd_abs _ _).mpr (s.three.trans s.base)
  have dn : |n|≤|L| := Int.le_of_dvd (abs_pos.mpr s.nonL)
    ((abs_dvd_abs _ _).mpr (s.partN.trans s.base))
  have hL : 1 < |L| := by
    have := Int.le_of_dvd (abs_pos.mpr s.nonL) d2
    omega
  obtain ⟨v,cv,ev⟩ := supply_norms hL dn d2 d3
  have cl := coprime_factor cv (show L∣ |L| by simp)
  obtain ⟨a,ca,ea⟩ := unit_res cl s.unit
  obtain ⟨p,hp,lb,ep⟩ := signed_prime s.nonL (s.three.trans s.base) ca
    (|B|+|n|+1)
  have cn := abs_nonneg n
  have cb := abs_nonneg B
  rw [abs_of_nonneg (by omega)] at lb
  have cp := coprime_factor (coprime_mod ep ca) s.base
  refine ⟨p,hp,by have := le_abs_self B;omega,?_⟩
  intro H
  obtain ⟨R,hr,er,sr,rep⟩ := ev (|H|+3*p^2)
  have ch := abs_nonneg H
  have hq := sq_nonneg p
  have pr : 0 < R := by omega
  have nr := mul_ne_zero s.nonB pr.ne'
  have le := Int.le_of_dvd (abs_pos.mpr nr) (show R∣ |b*R| from (dvd_abs _ _).mpr (dvd_mul_left _ _))
  have er' := er.of_dvd (show L∣ |L| by simp)
  have cr := coprime_factor (coprime_mod er' cl) s.base
  have h := s.apply (R*p) ((er'.mul ep).trans ea) ((sr.cube m).mul (cube_of_inert hp))
  rw [←mul_assoc] at h
  have nd : n+3*(b*R*p)≠0 := by
    rw [mul_assoc,mul_comm R p]
    exact avoid_zero s.nonB hp (by omega) pr.ne'
  exact ⟨R,by have := le_abs_self H;omega,by omega,pr,sr,(s.fixed cp).symm.mul_right
    (sr.coprime hp),(s.fixed cr).mul_left (coprime_factor cr s.partN),rep,h,
    reach (mul_ne_zero nr hp.ne) nd h⟩

theorem balanced (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ b : ℤ, b≠0 ∧ ∀ B : ℤ, ∃ p : ℤ, Inert p ∧ B < |p| ∧ ∀ H : ℤ, ∃ R : ℤ,
      H < R ∧ 3*p^2 < 16 * |b*R| ∧ Compatible n b p R := by
  obtain ⟨m,L,b,u,s⟩ := prepare hn ha
  exact ⟨b,s.nonB,s.extend⟩

#print axioms balanced
end ThreeCubesResearch.GUCone.Approx.Fixed
