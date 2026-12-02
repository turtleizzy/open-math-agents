import PrescribedSplice
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

namespace ThreeCubesResearch.PrescribedSplice
open Polynomial

/-- If the two endpoint moduli cover the possible common primes of the
evaluated coordinate pairs, the CRT construction gives *exact* common
content: after division by ab, every numerator is coprime to the denominator. -/
theorem exact_content (F : Fin 4 → ℤ[X]) (X Y : Fin 4 → ℤ) (a b m n : ℤ)
    (ha : a≠0) (hb : b≠0) (hc : IsCoprime (a*m) (b*n))
    (h0 : ∀ i, (F i).eval 0=a*X i) (h1 : ∀ i, (F i).eval 1=b*Y i)
    (hbad : ∀ (p : ℕ), p.Prime → ∀ (t : ℤ) (i : Fin 3),
      (p:ℤ) ∣ (F i.castSucc).eval t → (p:ℤ) ∣ (F 3).eval t → (p:ℤ) ∣ m ∨ (p:ℤ) ∣ n)
    (hx : ∀ (p : ℕ), p.Prime → (p:ℤ) ∣ m → ∀ i : Fin 3,
      ¬ ((p:ℤ) ∣ X i.castSucc ∧ (p:ℤ) ∣ X 3))
    (hy : ∀ (p : ℕ), p.Prime → (p:ℤ) ∣ n → ∀ i : Fin 3,
      ¬ ((p:ℤ) ∣ Y i.castSucc ∧ (p:ℤ) ∣ Y 3)) :
    ∃ t₀ : ℤ, ∀ k : ℤ, ∃ Q : Fin 4 → ℤ,
      (∀ i, (F i).eval (t₀+k*(a*m)*(b*n))=(a*b)*Q i) ∧
      (∀ i, b*Q i ≡ X i [ZMOD m]) ∧ (∀ i, a*Q i ≡ Y i [ZMOD n]) ∧
      (∀ i : Fin 3, IsCoprime (Q i.castSucc) (Q 3)) := by
  obtain ⟨t₀,ht⟩ := two_endpoints F X Y a b m n ha hb hc h0 h1
  refine ⟨t₀,fun k => ?_⟩
  obtain ⟨Q,hQ,hX,hY⟩ := ht k
  refine ⟨Q,hQ,hX,hY,fun i => ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
  apply Nat.coprime_of_dvd
  intro p hp hpnum hpden
  have hn : (p:ℤ) ∣ Q i.castSucc := Int.natCast_dvd.2 hpnum
  have hd : (p:ℤ) ∣ Q 3 := Int.natCast_dvd.2 hpden
  have e (j : Fin 4) (h : (p:ℤ) ∣ Q j) : (p:ℤ) ∣ (F j).eval (t₀+k*(a*m)*(b*n)) := by
    rw [hQ]
    exact dvd_mul_of_dvd_right h _
  rcases hbad p hp _ i (e _ hn) (e _ hd) with hm|hn'
  · exact hx p hp hm i ⟨((hX _).of_dvd hm).dvd_iff.mp (dvd_mul_of_dvd_right hn _),
      ((hX _).of_dvd hm).dvd_iff.mp (dvd_mul_of_dvd_right hd _)⟩
  · exact hy p hp hn' i ⟨((hY _).of_dvd hn').dvd_iff.mp (dvd_mul_of_dvd_right hn _),
      ((hY _).of_dvd hn').dvd_iff.mp (dvd_mul_of_dvd_right hd _)⟩

#print axioms exact_content
end ThreeCubesResearch.PrescribedSplice
