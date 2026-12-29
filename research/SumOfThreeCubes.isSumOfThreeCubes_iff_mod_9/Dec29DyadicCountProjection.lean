import Dec29DyadicCountSeparate
import Dec29DyadicCountFit
import Dec29DyadicCountBuckets

/-! Two plane coordinates and a single scalar residue. -/
namespace ThreeCubesResearch.DyadicCount

open Stride

variable {n D : ℤ} {A X Y : Vec} {T W : ℕ → Vec} {b i j : ℕ} {u : Fin 3}

theorem Row.same (f : Row n T) (bp : 0< b) (o : Odd b)
    (e : ∀ k, A-D • T (2^k*b)=(2:ℤ)^k • W k)
    (a : 2^i%b=2^j%b) (v : Fin 3) : W i v ≡ W j v [ZMOD b] := by
  have s : (2:ℤ)^i ≡ (2:ℤ)^j [ZMOD b] := by
    apply Int.modEq_iff_dvd.mpr
    exact_mod_cast (Nat.modEq_iff_dvd.mp (show 2^i ≡ 2^j [MOD b] from a))
  have q : IsCoprime (b:ℤ) 2 := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using (show Nat.Coprime b 2 from Nat.coprime_two_right.mpr o))
  have u (k : ℕ) : A v-D*T (2^k*b) v=(2:ℤ)^k*W k v := congrFun (e k) v
  have t : (2:ℤ)^i*W i v ≡ (2:ℤ)^j*W j v [ZMOD b] := by
    rw [←u,←u]
    exact (Int.ModEq.refl _).sub ((Int.modEq_iff_dvd.mpr (f.link bp i j v)).mul_left _)
  exact Int.modEq_iff_dvd.mpr (QuadLift.cancel q.pow_right (t.trans (s.symm.mul_right _)))

theorem projection (a : A u≠0) (x : polar X A=0) (y : polar Y A=0)
    (s : X (u+1)=Y (u+1)) (t : X (u+2)=Y (u+2)) : X=Y := by
  have h : (X u-Y u)*A u^2=0 := by
    unfold polar at x y
    fin_cases u
    · change X 1=Y 1 at s
      change X 2=Y 2 at t
      rw [s,t] at x
      change (X 0-Y 0)*A 0^2=0
      linear_combination x-y
    · change X 2=Y 2 at s
      change X 0=Y 0 at t
      rw [s,t] at x
      change (X 1-Y 1)*A 1^2=0
      linear_combination x-y
    · change X 0=Y 0 at s
      change X 1=Y 1 at t
      rw [s,t] at x
      change (X 2-Y 2)*A 2^2=0
      linear_combination x-y
  have l := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 a))
  ext k
  have w : k=u ∨ k=u+1 ∨ k=u+2 := by fin_cases u <;> fin_cases k <;> decide
  rcases w with rfl|rfl|rfl
  · exact l
  · exact s
  · exact t

#print axioms Row.same
#print axioms projection

end ThreeCubesResearch.DyadicCount
