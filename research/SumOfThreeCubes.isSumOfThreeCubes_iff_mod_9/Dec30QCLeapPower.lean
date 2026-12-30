import Dec30QCLeapResidual

/-! A long related prime power is present in every sufficiently large late observation. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem late_prime (row : Row n T) (f : Active T S) (u : Obs T S q i v)
    (x : dot V v=0) (k : mass S*j+i < g) (y : 2^g ≤ q) :
    ∃ p ∈ S, (p:ℤ)^j ∣ polar V (atDepth T p j) := by
  obtain ⟨d,h,l,z,t⟩ := residual u x
  have big : mass S^j < d := by
    by_contra! bad
    have b : d ≤ 2^(mass S*j) := by
      rw [pow_mul]
      exact bad.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    have m : (d:ℤ) ≤ (2:ℤ)^(mass S*j) := by exact_mod_cast b
    have c := z.trans (mul_le_mul m u.box.size (sz_nonneg _) (by positivity))
    change (q:ℤ) ≤ (2:ℤ)^(mass S*j)*2^i at c
    rw [← pow_add] at c
    have h' : q ≤ 2^(mass S*j+i) := by exact_mod_cast c
    exact (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) k).not_ge (y.trans h')
  obtain ⟨p,m,hp⟩ := occurs h f big
  have prime := (f p m).1
  have w : Near p j (T q) (atDepth T p j) := by
    apply Near.of_dvd
    intro c
    rw [← Nat.cast_pow]
    exact row.compatible _ _ (pow_pos prime.pos _) u.pos (hp.trans l) c
  have z0 : (p:ℤ)^j ∣ polar V (T q) := by
    rw [← Nat.cast_pow]
    exact (Int.ofNat_dvd.mpr hp).trans t
  exact ⟨p,m,(dvd_sub_right z0).mp (w.polar V).symm.dvd⟩

theorem propagate (row : Row n T) (hp : p.Prime)
    (t : (p:ℤ)^j ∣ polar V (atDepth T p j)) (e : i ≤ j) :
    (p:ℤ)^i ∣ polar V (atDepth T p i) :=
  (dvd_sub_right ((pow_dvd_pow _ e).trans t)).mp ((deeper row hp e).polar V).symm.dvd

theorem mass_pos (f : Active T S) : 0 < mass S :=
  Finset.prod_pos fun p h => (f p h).1.pos

theorem mass_bound (f : Active T S) (m : p ∈ S) : p ≤ 2^(mass S) :=
  (Nat.le_of_dvd (mass_pos f) (in_mass m)).trans Nat.lt_two_pow_self.le

#print axioms late_prime
#print axioms propagate
#print axioms mass_bound
end
end Leap

end ThreeCubesResearch.QC
