import Dec27NinthArm
import Dec26PatchCRT

/-! At primes away from the direction divisor we can use any residue triple after a permutation. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n v L w : ℤ}

def allowed (n : ℤ) := ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])

theorem pair_mod (n : ℤ) (hn : allowed n) (m : ℕ) (hm : m≠0) :
    ∃ x y z : ℤ, (x+y)^3+(x-y)^3+z^3 ≡ n [ZMOD (m:ℤ)] := by
  let : NeZero m := ⟨hm⟩
  obtain ⟨a,b,c,e⟩ := (LocalSolutions.finite_iff n).mpr hn _ hm
  have h : (a.val:ℤ)^3+(b.val:ℤ)^3+(c.val:ℤ)^3 ≡ n [ZMOD (m:ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa using e.symm
  have aux (a b c : ℤ) (g : a^3+b^3+c^3 ≡ n [ZMOD (m:ℤ)]) (p : 2∣a-b) :
      ∃ x y z : ℤ, (x+y)^3+(x-y)^3+z^3 ≡ n [ZMOD (m:ℤ)] := by
    obtain ⟨k,hk⟩ := p
    exact ⟨k+b,k,c,by rwa [show k+b+k=a by omega,show k+b-k=b by omega]⟩
  by_cases u : (2:ℤ)∣(a.val:ℤ)-b.val
  · exact aux _ _ _ h u
  by_cases v : (2:ℤ)∣(a.val:ℤ)-c.val
  · exact aux _ _ _ (by rwa [add_right_comm _ ((c.val:ℤ)^3)] : (a.val:ℤ)^3+
      (c.val:ℤ)^3+(b.val:ℤ)^3 ≡ n [ZMOD (m:ℤ)]) v
  exact aux (b.val:ℤ) c.val a.val (by rwa [add_comm _ ((a.val:ℤ)^3),← add_assoc]) (by omega)

theorem unit_mod (hn : allowed n) {m : ℕ} (hm : m≠0) (hc : IsCoprime L (m:ℤ)) :
    ∃ x y z : ℤ, F (L*(x+y)) (L*(x-y)) z ≡ n [ZMOD (m:ℤ)] := by
  obtain ⟨x,y,z,e⟩ := pair_mod n hn m hm
  obtain ⟨i,j,b⟩ := hc
  have f : L*i ≡ 1 [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr ⟨j,by linear_combination -b⟩
  refine ⟨i*x,i*y,z,?_⟩
  unfold F
  rw [←mul_add,←mul_sub,←mul_assoc,←mul_assoc]
  have a : L*i*(x+y) ≡ x+y [ZMOD (m:ℤ)] := by simpa using f.mul_right (x+y)
  have b' : L*i*(x-y) ≡ x-y [ZMOD (m:ℤ)] := by simpa using f.mul_right (x-y)
  exact (((a.pow 3).add (b'.pow 3)).add_right _).trans e

#print axioms unit_mod

end ThreeCubesResearch.Ninth
