import Dec26PrimitiveBad
import Dec26LiftRow
import InertPrimeCancellation

/-! Two shears differing by a nonzero step cannot give the same
inert prime divisor away from the determinant and the level. -/
namespace ThreeCubesResearch.PrimitiveLift

theorem apart {F : Type*} [Field F] {n L z w x y a b c d t X Y : F}
    (hi : Function.Injective (fun r : F => r^3))
    (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hn : n≠0)
    (hd : a*d-b*c≠0) (ht : t≠0)
    (f : Data n L z x y a b c d) (g : Data n L w X Y a b (c+t*a) (d+t*b))
    (he : z^3=n) (he' : w^3=n) : False := by
  have eq : w=z := hi (he'.trans he.symm)
  subst w
  have hz : z≠0 := by intro e; apply hn;rw [←he,e,zero_pow (by decide)]
  have hq : q a b≠0 := by
    intro h
    obtain ⟨ha,hb⟩ := anisotropic hi h3 h
    exact hd (by rw [ha,hb,zero_mul,zero_mul,sub_zero])
  have h₁ := (bad hi h3 f he).2
  have h₂ := (bad hi h3 g he).2
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hz)) ht) h2) hq
  unfold dot q at *
  linear_combination h₂-h₁

variable {n L z w x y a b c d t X Y δ : ℤ} {p : ℕ}

theorem Data.mod (f : Data n L z x y a b c d) (p : ℕ) :
    Data (n:ZMod p) L z x y a b c d := by
  obtain ⟨h₁,h₂,h₃⟩ := f
  constructor
  · have e := congrArg (fun t : ℤ => (t:ZMod p)) h₁
    unfold dot q at e ⊢
    push_cast at e
    exact e
  · have e := congrArg (fun t : ℤ => (t:ZMod p)) h₂
    unfold dot q at e ⊢
    push_cast at e
    exact e
  · have e := congrArg (fun t : ℤ => (t:ZMod p)) h₃
    unfold dot q at e ⊢
    push_cast at e
    exact e

theorem obs_cast (n L A δ : ℤ) :
    ((obstruction n L A δ : ℤ) : ZMod p) = obstruction (n:ZMod p) L A δ := by
  simp only [obstruction, NormGrid.N]
  push_cast
  rfl

theorem divides (hp : p.Prime) (hi : p%3=2)
    (f : Data n L z x y a b c d) (he : (p:ℤ) ∣ n-z^3) :
    (p:ℤ) ∣ obstruction n L (q a b) (a*d-b*c) := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : (3:ZMod p)≠0 := by
    change ((3:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    omega
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at he ⊢
  push_cast at he
  rw [obs_cast]
  unfold q
  push_cast
  exact (bad (InertPrimeCancellation.cube_bijective hi).1 h3 (f.mod p) (sub_eq_zero.mp he).symm).1

theorem distinct (hp : p.Prime) (hi : p%3=2)
    (hs : ¬(p:ℤ) ∣ 6*n*(a*d-b*c)*t)
    (f : Data n L z x y a b c d) (g : Data n L w X Y a b (c+t*a) (d+t*b))
    (he : (p:ℤ) ∣ n-z^3) (he' : (p:ℤ) ∣ n-w^3) : False := by
  have : Fact p.Prime := ⟨hp⟩
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at hs he he'
  push_cast at hs he he'
  obtain ⟨e,ht⟩ := mul_ne_zero_iff.mp hs
  obtain ⟨e,hd⟩ := mul_ne_zero_iff.mp e
  obtain ⟨h6,hn⟩ := mul_ne_zero_iff.mp e
  rw [show (6:ZMod p)=2*3 by norm_num] at h6
  obtain ⟨h2,h3⟩ := mul_ne_zero_iff.mp h6
  have f' := g.mod p
  push_cast at f'
  exact apart (InertPrimeCancellation.cube_bijective hi).1 h2 h3 hn hd ht (f.mod p) f'
    (sub_eq_zero.mp he).symm (sub_eq_zero.mp he').symm

#print axioms divides
#print axioms distinct
end ThreeCubesResearch.PrimitiveLift
