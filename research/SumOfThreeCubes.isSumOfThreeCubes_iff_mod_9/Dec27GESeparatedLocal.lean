import Dec27GESeparatedWild
import Dec26GUShanksForce
import Mathlib.Data.Nat.Factorization.Induction

/-! Exact congruence criterion in the separated representation
on all levels prime to three. -/

namespace ThreeCubesResearch.Dec27GE.Separated
open GUShanks

theorem prime_power (m : ℤ) (h : ¬3∣m) (h2 : m%8≠4)
    (p k : ℕ) [Fact p.Prime] : ∃ S d u v : ℤ, (p:ℤ)^k ∣ F S d u v-m := by
  apply reduce (p:=p) k
  by_cases e : p=2
  · subst p
    exact near_two h2
  by_cases f : p=3
  · subst p
    exact near_three h
  have prime : p.Prime := Fact.out
  have lo := prime.two_le
  have ne : p≠4 := by intro g; rw [g] at prime; exact (by decide : ¬Nat.Prime 4) prime
  exact near_good (by omega) m

theorem map_mod {n : ℕ} {S d u v S' d' u' v' : ℤ}
    (s : S ≡ S' [ZMOD (n:ℤ)]) (e : d ≡ d' [ZMOD (n:ℤ)])
    (a : u ≡ u' [ZMOD (n:ℤ)]) (b : v ≡ v' [ZMOD (n:ℤ)]) :
    F S d u v ≡ F S' d' u' v' [ZMOD (n:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff] at *
  unfold F
  push_cast
  rw [s,e,a,b]

theorem congruence (m : ℤ) (h : ¬3∣m) (h2 : m%8≠4)
    (N : ℕ) (hN : 0<N) : ∃ S d u v : ℤ, m ≡ F S d u v [ZMOD (N:ℤ)] := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,0,0,by unfold Int.ModEq; simp⟩
  | prime_pow p k hp hk =>
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨S,d,u,v,e⟩ := prime_power m h h2 p k
    exact ⟨S,d,u,v,Int.modEq_iff_dvd.mpr (by simpa using e)⟩
  | coprime a b ha hb ab ih ij =>
    obtain ⟨S,d,u,v,e⟩ := ih (by omega)
    obtain ⟨T,f,x,y,g⟩ := ij (by omega)
    have cp : IsCoprime (a:ℤ) b := by simpa [Int.isCoprime_iff_nat_coprime] using ab
    obtain ⟨p,p₁,p₂⟩ := simultaneous cp S T
    obtain ⟨q,q₁,q₂⟩ := simultaneous cp d f
    obtain ⟨r,r₁,r₂⟩ := simultaneous cp u x
    obtain ⟨s,s₁,s₂⟩ := simultaneous cp v y
    refine ⟨p,q,r,s,?_⟩
    rw [Nat.cast_mul]
    exact combine cp (e.trans (map_mod p₁ q₁ r₁ s₁).symm) (g.trans (map_mod p₂ q₂ r₂ s₂).symm)

theorem local_iff (m : ℤ) (h : ¬3∣m) :
    (∀ N : ℕ, 0<N → ∃ S d u v : ℤ, (N:ℤ) ∣ F S d u v-m) ↔ m%8≠4 := by
  constructor
  · intro all
    obtain ⟨S,d,u,v,e⟩ := all 8 (by decide)
    have eq : m ≡ F S d u v [ZMOD 8] := Int.modEq_iff_dvd.mpr e
    unfold Int.ModEq at eq
    rw [eq]
    exact two_obstruction S d u v
  · intro h2 N hN
    obtain ⟨S,d,u,v,e⟩ := congruence m h h2 N hN
    exact ⟨S,d,u,v,Int.modEq_iff_dvd.mp e⟩

#print axioms prime_power
#print axioms congruence
#print axioms local_iff

end ThreeCubesResearch.Dec27GE.Separated
