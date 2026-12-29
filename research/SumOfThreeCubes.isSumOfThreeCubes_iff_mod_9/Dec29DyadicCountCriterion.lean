import Dec29DyadicCountPrime

/-! The simultaneous count criterion for exact integer solubility, and a version using just a dyadic height constraint. -/
namespace ThreeCubesResearch.DyadicCount

open Stride XS
open QuadLift (Box)

variable {n : ℤ} {T : ℕ → Vec}

theorem Row.recover (f : Row n T) (d : Light T)
    (u : ∀ p : ℕ, p.Prime → Odd p → Many T p) : Represented n := by
  by_contra hn
  obtain ⟨D,A,l⟩ := f.rational d hn
  exact hn (f.solve l u)

theorem constant (X : Vec) (e : cube X=n) :
    Row n (fun _ => X) ∧ Uniform (fun _ => X) ∧
      ∀ p : ℕ, p.Prime → Odd p → Many (fun _ => X) p := by
  obtain ⟨t,h⟩ := Block.width_exists X
  have a (b K j : ℕ) (p : 0< b) (c : 2^t≤ K) : Small (fun _ => X) b K j := by
    intro i
    have z : 1≤(↑(2^j*b:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos (by positivity) p
    exact (h i).trans ((show (2:ℤ)^t≤ K by exact_mod_cast c).trans
      (le_mul_of_one_le_left (by positivity) z))
  exact ⟨⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [e]⟩,
    ⟨2^t,by positivity,fun b p j => a b _ j p
      (le_mul_of_one_le_right (Nat.zero_le _) (Nat.sqrt_pos.mpr p))⟩,
    fun p hp _ => many_of_bound (C:=2^t) hp (by positivity)
      (fun k j => a _ _ j (pow_pos hp.pos k) le_rfl)⟩

theorem criterion (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    ∃ T : ℕ → Vec, Row n T ∧ Light T ∧ ∀ p : ℕ, p.Prime → Odd p → Many T p := by
  constructor
  · rintro ⟨x,y,z,e⟩
    obtain ⟨a,b,c⟩ := constant ![x,y,z] (n:=n) e
    exact ⟨_,a,b.light,c⟩
  · rintro ⟨T,f,d,u⟩
    exact f.recover d u

theorem all_primes (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
    ∃ T : ℕ → Vec, Row n T ∧ Uniform T ∧ ∀ p : ℕ, p.Prime → Odd p → Many T p := by
  constructor
  · rintro ⟨x,y,z,e⟩
    exact ⟨_,constant ![x,y,z] e⟩
  · rintro ⟨T,f,d,u⟩
    exact f.recover d.light u

#print axioms Row.recover
#print axioms criterion
#print axioms all_primes

end ThreeCubesResearch.DyadicCount
