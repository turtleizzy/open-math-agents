import Dec30NXZBound

/-! A four-prime sieve closes the finite range for integer cube values. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

namespace Cubic42

def hit (u : ℤ) (p e : ℕ) := decide (((u%p)^e)%p ≤ 1)

theorem hit_cube (z : ℤ) (p e : ℕ) (hp : p.Prime) (he : 3*e=p-1) :
    hit (z^3) p e := by
  have h := hp.one_lt
  have : Fact p.Prime := ⟨hp⟩
  have k : (((z^3%p)^e : ℤ) : ZMod p) = (z:ZMod p)^(p-1) := by
    rw [Int.cast_pow,ZMod.intCast_mod,Int.cast_pow,←pow_mul,he]
  simp only [hit,decide_eq_true_eq]
  by_cases h0 : (z:ZMod p)=0
  · rw [h0,zero_pow (by omega : p-1≠0),←Int.cast_zero,ZMod.intCast_eq_intCast_iff'] at k
    rw [k,Int.zero_emod]
    decide
  rw [ZMod.pow_card_sub_one_eq_one h0,←Int.cast_one,ZMod.intCast_eq_intCast_iff'] at k
  rw [k,Int.emod_eq_of_lt (by decide) (by omega)]

def hits (t : ℤ) :=
  let k := K t
  hit k 73 24 && hit k 151 50 && hit k 97 32 && hit k 13 4

theorem sieve : ∀ i : Fin 111, hits ((i.val:ℤ)-55) → (i.val:ℤ)-55=0 ∨ (i.val:ℤ)-55=1 := by
  decide +kernel

theorem iff (t : ℤ) : (∃ z : ℤ, K t=z^3) ↔ t=0 ∨ t=1 := by
  constructor
  · rintro ⟨z,e⟩
    have h := abs_lt.mp (bound e)
    let i : Fin 111 := ⟨(t+55).toNat,by omega⟩
    have j : (i.val:ℤ)-55=t := by simp only [i];omega
    have k := sieve i
    rw [j] at k
    apply k
    simp only [hits,Bool.and_eq_true,e]
    exact ⟨⟨⟨hit_cube z 73 24 (by decide) rfl,hit_cube z 151 50 (by decide) rfl⟩,
      hit_cube z 97 32 (by decide) rfl⟩,hit_cube z 13 4 (by decide) rfl⟩
  rintro (rfl|rfl)
  · exact ⟨-243,by decide +kernel⟩
  exact ⟨9,by decide +kernel⟩

#print axioms sieve
#print axioms iff
end Cubic42

end ThreeCubesResearch.NX
