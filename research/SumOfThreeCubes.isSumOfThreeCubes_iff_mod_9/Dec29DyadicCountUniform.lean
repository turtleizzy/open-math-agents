import Dec29DyadicCountIntegral
import Dec29DyadicCountRational

/-! The all-moduli construction has uniformly bounded size after division by q times the square root of the odd factor. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open QuadLift (Box Family Good)

def Uniform (T : ℕ → Vec) :=
  ∃ C : ℕ, 0< C ∧ ∀ b : ℕ, 0< b → ∀ j : ℕ, Small T b (C*b.sqrt) j

variable {n D C : ℤ} {A : Vec} {T : ℕ → Vec}

theorem Uniform.light (u : Uniform T) : Light T := by
  obtain ⟨K,k,v⟩ := u
  obtain ⟨x,c⟩ := height (K:ℤ)
  refine ⟨x*10000000000000,?_⟩
  intro j l i
  have h : |T (2^j) i|≤(2:ℤ)^j*K := by simpa using v 1 Nat.one_pos j i
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (le_abs_self _)
  exact c.mono ((Nat.le_div_iff_mul_le (by decide : 0<10000000000000)).mpr l)

theorem bound (f : Family n D A C T) (g : Good n D A) : Uniform T := by
  have c := f.pos
  refine ⟨C.natAbs,Int.natAbs_pos.mpr c.ne',?_⟩
  intro b bp j i
  have e : IsCoprime D ((2^j:ℕ):ℤ) := by push_cast;exact g.two.pow_right
  apply (f.bound e (by positivity) bp i).trans_eq
  rw [Nat.cast_mul C.natAbs,←Int.abs_eq_natAbs,abs_of_pos c]
  ring

theorem family_limit (f : Family n D A C T) (g : Good n D A) : Limit n D A T := by
  refine ⟨by have := g.big;omega,g.level,?_⟩
  intro j i
  obtain ⟨G,B,t,u,_,_,v,_⟩ := f.data (2^j) (by positivity)
  have z : B=1 := by
    have c := u.bcop (g.two.pow_right (n:=j))
    have l : B.Coprime (2^j) := by
      simpa [Int.isCoprime_iff_nat_coprime,Int.natAbs_pow] using c
    exact l.eq_one_of_dvd (by rw [←u.eq];exact dvd_mul_left _ _)
  have d := u.eq
  rw [z,mul_one] at d
  simpa only [d,Nat.cast_pow,Nat.cast_ofNat,Pi.smul_apply,smul_eq_mul] using (v.good i).dvd

#print axioms Uniform.light
#print axioms bound
#print axioms family_limit

end ThreeCubesResearch.DyadicCount
