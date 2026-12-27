import Dec27MxSupply

/-! Even a single frame working at every modulus need not carry an
integral triple. There are arbitrarily large such frames for every
nonzero admissible signed level. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed
open Dec26GCMatrix Matrix

variable {n b p R B : ℤ}

theorem avoid_zero (nb : b≠0) (hp : Inert p) (hn : |n| < |p|) (nr : R≠0) :
    n+3*(b*(p*R)) ≠ 0 := by
  intro e
  have h : p∣n := ⟨-3*b*R,by linear_combination e⟩
  have ne : n≠0 := by
    intro h0
    apply mul_ne_zero (by decide : (3:ℤ)≠0) (mul_ne_zero nb (mul_ne_zero hp.ne nr))
    rwa [h0,zero_add] at e
  exact hp.nonunit ((hp.coprime ne hn).isUnit_of_dvd h)

theorem grow (h : |B| < |p|) (hp : Inert p) (nb : b≠0) : B < |b*p| := by
  have le := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero nb hp.ne))
    ((abs_dvd_abs _ _).mpr (dvd_mul_left p b))
  exact lt_of_le_of_lt (le_abs_self B) (h.trans_le le)

def Exact (n k : ℤ) : Prop := ∃ U : Mat, test n 0 U ∧ (frame U).det= -k

theorem strict (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (B : ℤ) :
    ∃ k : ℤ, B < |k| ∧ k≠0 ∧ n+3*k≠0 ∧ All n k ∧ Reachable n k ∧ ¬Exact n k := by
  obtain ⟨m,L,b,u,s⟩ := prepare hn ha
  obtain ⟨p,hp,lb,eq⟩ := signed_prime s.nonL (s.three.trans s.base) s.unit
    (|B|+8* |n|+16* |b|+1)
  have ap := abs_nonneg B
  have an := abs_nonneg n
  have ab := abs_nonneg b
  rw [abs_of_nonneg (by omega)] at lb
  have nk := mul_ne_zero s.nonB hp.ne
  have nd : n+3*(b*p)≠0 := by
    simpa only [mul_one] using avoid_zero s.nonB hp (by omega : |n| < |p|) one_ne_zero
  have localAll := s.apply p eq (cube_of_inert hp)
  refine ⟨b*p,grow (by omega) hp s.nonB,nk,nd,localAll,reach nk nd localAll,?_⟩
  rintro ⟨U,hf,he⟩
  have cp := (s.fixed (coprime_factor (coprime_mod eq s.unit) s.base)).symm
  have le₂ := pow_le_pow_right₀ (by omega : 1 ≤ |p|) (by decide : 1≤2)
  have le₃ := pow_le_pow_right₀ (by omega : 1 ≤ |p|) (by decide : 1≤3)
  rw [pow_one,sq_abs] at le₂
  rw [pow_one] at le₃
  have bad := Approx.obstruction hp cp s.nonB he hf
  omega

#print axioms strict
end ThreeCubesResearch.GUCone.Approx.Fixed
