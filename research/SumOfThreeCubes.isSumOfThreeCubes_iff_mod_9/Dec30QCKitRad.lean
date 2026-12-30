import Dec30QCKitColor
import Mathlib.Data.Nat.GCD.BigOperators

/-! Independent prime radicands and cube-free products indexed by ternary vectors. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

abbrev Labels (k : ℕ) := Fin k → Fin 3

structure Base (k : ℕ) where
  a : Fin k → ℕ
  inj : Function.Injective a
  pp : ∀ i, (a i).Prime
  inert : ∀ i, a i % 3 = 2

theorem inert_factor (n : ℕ) (h : n % 3 = 2) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨n,hp,dvd_refl _,h⟩
    obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    have t : a%3=2 ∨ b%3=2 := by
      rw [←e,Nat.mul_mod] at h
      have f : ∀ i j : ℕ, i < 3 → j < 3 → i=2 ∨ j=2 ∨ (i*j)%3 ≠ 2 := by
        intro i j hi hj
        interval_cases i <;> interval_cases j <;> decide
      exact (or_assoc.mpr (f _ _ (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)))).resolve_right
        (fun u => u h)
    rcases t with u|u
    · obtain ⟨p,hp,d,h⟩ := ih a ha u
      exact ⟨p,hp,e ▸ dvd_mul_of_dvd_left d _,h⟩
    obtain ⟨p,hp,d,h⟩ := ih b hb u
    exact ⟨p,hp,e ▸ dvd_mul_of_dvd_right d _,h⟩

theorem many_inert (M : ℕ) : ∃ p : ℕ, p.Prime ∧ M < p ∧ p%3=2 := by
  have nz := Nat.factorial_pos M
  obtain ⟨p,hp,d,h⟩ := inert_factor (3*M.factorial-1) (by omega)
  refine ⟨p,hp,?_,h⟩
  by_contra! e
  have f := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos e) 3
  have z := Nat.dvd_sub f d
  rw [show 3*M.factorial-(3*M.factorial-1)=1 by omega] at z
  exact hp.not_dvd_one z

theorem many_primes (k M : ℕ) :
    ∃ a : Fin k → ℕ, Function.Injective a ∧
      ∀ i, (a i).Prime ∧ M < a i ∧ a i % 3 = 2 := by
  induction k generalizing M with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p,hp,hl,he⟩ := many_inert M
    obtain ⟨a,inj,h⟩ := ih p
    have f : p ∉ Set.range a := by
      rintro ⟨i,e⟩
      exact (h i).2.1.ne e.symm
    refine ⟨Fin.cons p a,Fin.cons_injective_of_injective f inj,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hp,hl,he⟩
    simp only [Fin.cons_succ]
    exact ⟨(h j).1,hl.trans (h j).2.1,(h j).2.2⟩

namespace Base
variable {k p : ℕ} (b : Base k)

def c (x : Labels k) := ∏ i, (b.a i)^(x i).val

theorem factor (x : Labels k) (i : Fin k) : (b.c x).factorization (b.a i) = (x i).val := by
  rw [c,Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (b.pp j).ne_zero),
    Finset.sum_eq_single i]
  · simp [(b.pp i).factorization_pow]
  · intro j _ ne
    rw [(b.pp j).factorization_pow,Finsupp.single_eq_of_ne (b.inj.ne ne.symm)]
  · simp

theorem not_cube {x : Labels k} (hx : x ≠ 0) : ¬∃ z : ℤ, z^3=(b.c x:ℤ) := by
  rintro ⟨z,e⟩
  have h : z.natAbs^3=b.c x := by simpa using congrArg Int.natAbs e
  apply hx
  ext i
  have f := b.factor x i
  rw [←h,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at f
  change (x i).val = 0
  omega

theorem cop {p : ℕ} (h : ∀ i, p.Coprime (b.a i)) (x : Labels k) :
    p.Coprime (b.c x) :=
  Nat.coprime_prod_right_iff.mpr fun i _ => (h i).pow_right _

theorem carry (x y : Labels k) : ∃ t : ℕ, b.c x * b.c y^2 = b.c (x-y) * t^3 := by
  let f (i : Fin k) := ((x i).val + 2*(y i).val)/3
  have e : ∀ u v : Fin 3, u.val + v.val*2 = (u-v).val + ((u.val + 2*v.val)/3)*3 := by decide
  refine ⟨∏ i, b.a i ^ f i,?_⟩
  simp only [c,←Finset.prod_pow,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact congrArg (b.a i ^ ·) (e _ _)

#print axioms not_cube
#print axioms carry
end Base

end Kit

end ThreeCubesResearch.QC
