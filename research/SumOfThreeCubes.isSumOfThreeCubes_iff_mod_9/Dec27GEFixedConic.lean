import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! A local obstruction to a fixed conic lift of a triple. This implication
    does not apply to unrestricted representations by three cubes. -/

namespace ThreeCubesResearch.Dec27GE.FixedConic

theorem obstruction {R : Type*} [CommRing R] [IsDomain R]
    (k P L G M U D n r s b d : R)
    (hk : Prime k) (hp : ¬k ∣ P) (hl : ¬k ∣ L) (hd : ¬k ∣ D)
    (hc : (M*s-U*r)^2 + k*b^2 = D*d^2)
    (he : P*n + L*r^3 = k*s*(G*r^2-b^2))
    (hn : k^2 ∣ n) : k^3 ∣ n := by
  obtain ⟨v, rfl⟩ := hn
  have hr : k ∣ L*r^3 := by
    refine ⟨s*(G*r^2-b^2)-P*k*v, ?_⟩
    linear_combination he
  obtain ⟨a, rfl⟩ := hk.dvd_of_dvd_pow ((hk.dvd_or_dvd hr).resolve_left hl)
  have ht : P*k*v + L*k^2*a^3 = s*(G*k^2*a^2-b^2) := by
    apply mul_left_cancel₀ hk.ne_zero
    linear_combination he
  have hh : k ∣ s*b^2 := by
    refine ⟨s*G*k*a^2-P*v-L*k*a^3, ?_⟩
    linear_combination ht
  have hb : k ∣ b := by
    rcases hk.dvd_or_dvd hh with hs|hb
    · obtain ⟨w, rfl⟩ := hs
      have hdd : k ∣ D*d^2 := by
        refine ⟨k*(M*w-U*a)^2+b^2, ?_⟩
        linear_combination -hc
      obtain ⟨e, rfl⟩ := hk.dvd_of_dvd_pow ((hk.dvd_or_dvd hdd).resolve_left hd)
      apply hk.dvd_of_dvd_pow (n := 2)
      refine ⟨D*e^2-(M*w-U*a)^2, ?_⟩
      apply mul_left_cancel₀ hk.ne_zero
      linear_combination hc
    · exact hk.dvd_of_dvd_pow hb
  obtain ⟨c, rfl⟩ := hb
  have hv : k ∣ P*v := by
    refine ⟨s*(G*a^2-c^2)-L*a^3, ?_⟩
    apply mul_left_cancel₀ hk.ne_zero
    linear_combination ht
  obtain ⟨z, rfl⟩ := (hk.dvd_or_dvd hv).resolve_left hp
  exact ⟨z, by ring⟩

def M (p q : ℤ) := q^3+4*p^3

def lift (p q k x y z b : ℤ) : Prop :=
    ((q^3-2*p^3)*(x+y)+6*p^2*q*z)^2 + k*b^2 =
      -3*q^3*M p q*(x-y)^2

theorem equation (p q k x y z b : ℤ) (h : lift p q k x y z b) :
    let s := x+y
    let r := p*s-q*z
    4*M p q*q^3*(x^3+y^3+z^3) + 4*M p q*r^3 =
      s*(12*p*(q^3+p^3)*r^2-k*b^2) := by
  unfold lift M at h
  dsimp only [M]
  linear_combination (x+y)*h

theorem excludes (p q k f x y z b : ℤ) (hk : Prime k)
    (hp : ¬k ∣ 4*M p q*q^3) (hl : ¬k ∣ 4*M p q)
    (hd : ¬k ∣ -3*q^3*M p q) (hf : 12*p*(q^3+p^3) = k*f)
    (h : lift p q k x y z b)
    (hn : k^2 ∣ x^3+y^3+z^3) : k^3 ∣ x^3+y^3+z^3 := by
  have he := equation p q k x y z b h
  dsimp only at he
  rw [hf] at he
  refine obstruction k (4*M p q*q^3) (4*M p q) f (M p q) (6*p^2)
    (-3*q^3*M p q) _ (p*(x+y)-q*z) (x+y) b (x-y) hk hp hl hd ?_ ?_ hn
  · unfold lift M at h
    unfold M
    linear_combination h
  · linear_combination he

theorem excludes1559 (x y z b : ℤ) (h : lift (-2352) 793 1559 x y z b)
    (hn : 1559^2 ∣ x^3+y^3+z^3) : 1559^3 ∣ x^3+y^3+z^3 := by
  have hk : Prime (1559 : ℤ) := Int.prime_iff_natAbs_prime.mpr
    (show Nat.Prime 1559 by norm_num)
  exact excludes (-2352) 793 1559 (36*(28*2833)^2) x y z b
    hk (by decide) (by decide) (by decide) (by decide) h hn

#print axioms obstruction
#print axioms equation
#print axioms excludes
#print axioms excludes1559

end ThreeCubesResearch.Dec27GE.FixedConic
