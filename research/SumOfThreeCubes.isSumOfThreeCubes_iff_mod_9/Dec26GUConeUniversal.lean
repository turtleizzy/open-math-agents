import Dec26GUConeSeed
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.OrderOfElement

/-! Every signed level has the two exact trace tests and an unbounded
third trace divisible by arbitrarily high powers of any sufficiently
large prime congruent to two modulo three. -/
namespace ThreeCubesResearch.GUCone
open Matrix

variable {n m : ℤ} {p : ℕ}

theorem Partial.neg (h : Partial n m) : Partial (-n) m := by
  intro B
  obtain ⟨t,U,d,b,⟨hn,ht,hq,hx,hy,hz⟩,hu⟩ := h B
  refine ⟨-t,-U,d.neg_right,by rw [abs_neg];exact b,?_,by rw [frame_neg];exact hu.neg⟩
  simp [test,det_neg,hn,ht,hq,hx,hy,hz]

theorem cubes_of_coprime {d : ℕ} (hd : 1<d) (h : d.totient.Coprime 3) :
    Cubes (ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  have hc : (Nat.card (ZMod d)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    exact h
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hc.pow_left_bijective.2 x
  exact ⟨y,by simpa using congrArg Units.val hy,y.isUnit⟩

theorem inert (hp : p.Prime) (he : p%3=2)
    (hc : IsCoprime (p:ℤ) (block n)) (e : ℕ) :
    Partial n (p^(e+1):ℤ) := by
  have ht : 1<p^(e+1) := one_lt_pow₀ hp.one_lt (by omega)
  have c : (p^(e+1)).totient.Coprime 3 := by
    rw [Nat.totient_prime_pow_succ hp]
    have cp : p.Coprime 3 := by rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd];omega
    have cd : (p-1).Coprime 3 := by
      rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
      omega
    exact (cp.pow_left e).mul_left cd
  have h := fixed (n:=n) ht (by rw [Nat.cast_pow];exact hc.pow_left)
    (cubes_of_coprime ht c)
  rwa [Nat.cast_pow] at h

private theorem prime_factor :
    ∀ d : ℕ, d%3=2 → ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p∣d := by
  refine induction_on_primes (motive:=fun d => d%3=2 → ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p∣d)
    (by intro h;omega) (by intro h;omega) ?_
  intro p a hp ih h
  by_cases e : p%3=2
  · exact ⟨p,hp,e,dvd_mul_right _ _⟩
  have ea : a%3=2 := by
    rw [Nat.mul_mod] at h
    rcases (show p%3=0 ∨ p%3=1 by omega) with m|m <;> rw [m] at h <;> simp at h
    omega
  obtain ⟨q,hq,h₂,hd⟩ := ih ea
  exact ⟨q,hq,h₂,dvd_mul_of_dvd_right hd _⟩

theorem avoid (h : 0≤n) (M : ℕ) :
    ∃ p : ℕ, M<p ∧ p.Prime ∧ p%3=2 ∧ IsCoprime (p:ℤ) (block n) := by
  have hb : 0<block n := by unfold block coeff lead;positivity
  let B := (block n).toNat * M.factorial
  have hB : 0<B := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  obtain ⟨p,hp,h₂,k,hk⟩ := prime_factor (3*B-1) (by omega)
  have eq : 3*B=p*k+1 := by omega
  have hd : ¬p∣B := by
    intro d
    obtain ⟨j,hj⟩ := d
    have e : (p:ℤ)*(3*j-k)=1 := by
      have he : 3*(B:ℤ)=(p:ℤ)*k+1 := by exact_mod_cast eq
      have hl : (B:ℤ)=(p:ℤ)*j := by exact_mod_cast hj
      linear_combination he-3*hl
    have hu := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left (e.symm ▸ isUnit_one))
    have := hp.two_le
    omega
  refine ⟨p,?_,hp,h₂,?_⟩
  · by_contra! hm
    exact hd (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hm) _)
  have he : 3*(B:ℤ)=(p:ℤ)*k+1 := by exact_mod_cast eq
  unfold B at he
  rw [Nat.cast_mul,Int.toNat_of_nonneg hb.le] at he
  exact ⟨-k,3*(M.factorial:ℤ),by linear_combination he⟩

theorem universal (n : ℤ) (M : ℕ) :
    ∃ p : ℕ, M<p ∧ p.Prime ∧ p%3=2 ∧ ∀ e : ℕ, Partial n (p^(e+1):ℤ) := by
  rcases le_total 0 n with h|h
  · obtain ⟨p,hp,h₁,h₂,hc⟩ := avoid h M
    exact ⟨p,hp,h₁,h₂,inert h₁ h₂ hc⟩
  obtain ⟨p,hp,h₁,h₂,hc⟩ := avoid (n:= -n) (by omega) M
  exact ⟨p,hp,h₁,h₂,fun e => by simpa using (inert h₁ h₂ hc e).neg⟩

#print axioms inert
#print axioms universal
end ThreeCubesResearch.GUCone
