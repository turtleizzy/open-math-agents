import Dec29WildThreeInput

/-! The order eleven divisibility test alone allows a primitive triple. -/
namespace ThreeCubesResearch.WildThree

variable {S : Type*} [CommRing S]

def first (p t : S) := p*b t + 2*a t
def second (p t : S) := p*b t - 2*a t
def third (p t : S) := 2*p*(v t - b t)

theorem three (p t : S) (hp : p^2 = 3) :
    p^11 ∣ first p t ^ 3 + second p t ^ 3 + third p t ^ 3 := by
  have h : first p t ^ 3 + second p t ^ 3 + third p t ^ 3 =
      2*p^3*form (a t) (b t) (v t) := by
    unfold first second third form
    linear_combination -8*p*(a t)^2*b t*hp
  obtain ⟨n,hn⟩ := divisible t
  have h8 : p^8 = 81 := by
    rw [show (8 : ℕ) = 2*4 by decide, pow_mul, hp]
    ring
  refine ⟨2*n, ?_⟩
  rw [h, hn, ← h8]
  ring

variable {T : Type*} [CommRing T]

theorem map_all (g : S →+* T) (p t : S) :
    g (first p t) = first (g p) (g t) ∧ g (second p t) = second (g p) (g t) ∧
    g (third p t) = third (g p) (g t) := by
  simp only [first, second, third, a, b, v, A, B, V, E, r, y, L, M, K, h, f, map_pow,
    map_mul, map_add, map_neg, map_sub, map_one, map_ofNat, and_self]

theorem values (p : S) (hp : p^2 = 3) :
    first p 0 = p^3 ∧ second p 0 = p^3 ∧ third p 0 = -2*p^3 := by
  simp only [first, second, third, a, b, v, A, B, V, E, r, y, L, M, K, h, f,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 6 ≠ 0),
    mul_zero, zero_mul, add_zero, zero_add, one_pow, mul_one, neg_zero, sub_zero, zero_sub]
  rw [pow_succ p 2, hp]
  constructor
  · ring
  constructor <;> ring

#print axioms three
#print axioms values

end ThreeCubesResearch.WildThree
