import Dec30QCBandOne

/-! The fourth power of each active modulus costs at most ninth power height with two rational limits. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem two (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (hp : p.Prime) (hr : r.Prime) (ne : p ≠ r)
    (a : Rotor.RationalAt T p) (b : Rotor.RationalAt T r) :
    ∃ K : ℤ, 0 < K ∧ ∀ q v, Supported S q → v ≠ 0 → Seven.parallel q v (T q) →
      (q:ℤ)^4 ≤ K*sz v^9 := by
  obtain ⟨D,A,dn,ap⟩ := a
  have ar := Rotor.unify row s nc hp hr dn ap b
  obtain ⟨C,g⟩ := growth s
  obtain ⟨L,l,t⟩ := charge_zero row s nc f hp dn ap
  obtain ⟨K,k,w⟩ := charge_upper row s S D A
  let H := max (L^4) (cut C p*cut C r*K)
  have m : 0 < H := (pow_pos l _).trans_le (le_max_left ..)
  refine ⟨H,m,?_⟩
  intro q v h z u
  have y := sz_pos z
  by_cases e : charge D A v (T q)=0
  · have d := pow_le_pow_left₀ (by positivity) (t q v h z u e) 4
    rw [mul_pow] at d
    exact d.trans (mul_le_mul (le_max_left ..) (pow_le_pow_right₀ y (by decide))
      (by positivity) m.le)
  obtain ⟨i,x,d⟩ := visit_anchor row g hp h.pos z u ap
  obtain ⟨j,z',d'⟩ := visit_anchor row g hr h.pos z u ar
  have co := (((Nat.coprime_primes hp hr).mpr ne).pow i j).isCoprime
  rw [Nat.cast_pow,Nat.cast_pow] at co
  have vx := cut_pos g.pos hp.pos
  have vy := cut_pos g.pos hr.pos
  have m' := (Int.le_of_dvd (abs_pos.mpr e) ((dvd_abs ..).mpr (co.mul_dvd d d'))).trans (w q v h z u)
  calc
    _ = (q:ℤ)^2*q^2 := by ring
    _ ≤ _ := mul_le_mul x z' (by positivity) (by positivity)
    _ = cut C p*cut C r*sz v^6*((p:ℤ)^i*r^j) := by ring
    _ ≤ cut C p*cut C r*sz v^6*(K*sz v^3) := mul_le_mul_of_nonneg_left m' (by positivity)
    _ = cut C p*cut C r*K*sz v^9 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

#print axioms two
end
end Band

end ThreeCubesResearch.QC
