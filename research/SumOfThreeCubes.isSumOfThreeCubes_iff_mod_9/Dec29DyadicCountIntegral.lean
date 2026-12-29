import Dec29DyadicCountBound
import Dec29DyadicCountMany

/-! An unbounded count relative to bK² at each odd prime removes the entire rational denominator. -/
namespace ThreeCubesResearch.DyadicCount

open Stride Block XS
open QuadLift (Box)

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec}

theorem Row.same_limit (f : Row n T) (l : Limit n D A T)
    {p : ℕ} (hp : p.Prime) (o : Odd p) (g : Many T p)
    (r : ℕ) (i : Fin 3) (nc : coeff A i≠0) : (p:ℤ)^r∣A i-D*T (p^r) i := by
  by_contra a
  obtain ⟨t,x⟩ := width_exists A
  obtain ⟨s,y⟩ := Stride.height D
  let H : ℕ := 2^(t+s)
  have v : Box H A := fun z => by unfold H;push_cast;exact (x.mono (Nat.le_add_right t s) z)
  have d : |D|≤(H:ℤ) := by unfold H;push_cast;exact (y.mono (Nat.le_add_left s t))
  obtain ⟨h,K,J,S,rh,k,b,z⟩ := g.deep hp (cost (factor p r (coeff A i)) H) r
  exact b.not_ge (f.count l nc hp o rh a (by unfold H;positivity) v d k z)

theorem Row.cancel_den (f : Row n T) (l : Limit n D A T) (hn : ¬Represented n)
    (g : ∀ p : ℕ, p.Prime → Odd p → Many T p) (i : Fin 3) : D∣A i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp pd
  have q : (p:ℤ)^r∣D := by simpa using Int.natCast_dvd.mpr pd
  suffices (p:ℤ)^r∣A i from Int.natCast_dvd.mp (by simpa using this)
  by_cases u : p=2
  · subst p
    norm_num at q
    simpa using (dvd_sub_left (dvd_mul_of_dvd_left q (T (2^r) i))).mp (l.close r i)
  have o := hp.odd_of_ne_two u
  have c := f.same_limit l hp o (g p hp o) r i (coeff_ne hn l.nz l.level i)
  exact (dvd_sub_left (dvd_mul_of_dvd_left q (T (p^r) i))).mp c

theorem Row.solve (f : Row n T) (l : Limit n D A T)
    (g : ∀ p : ℕ, p.Prime → Odd p → Many T p) : Represented n := by
  by_contra hn
  choose X v using f.cancel_den l hn g
  apply hn
  refine ⟨X 0,X 1,X 2,mul_left_cancel₀ (pow_ne_zero 3 l.nz) ?_⟩
  have h := l.level
  unfold cube at h
  rw [v,v,v] at h
  linear_combination h

#print axioms Row.same_limit
#print axioms Row.cancel_den
#print axioms Row.solve

end ThreeCubesResearch.DyadicCount
