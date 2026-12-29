import Dec29QuadLiftSingle

/-! Split a positive chain at the primes of D and choose matching quadratic roots. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

structure Cut (D : ℤ) (q g b : ℕ) : Prop where
  eq : g*b=q
  gp : 0< g
  bp : 0< b
  dg : IsCoprime D (g:ℤ)
  power : ∃ k : ℕ, (b:ℤ)∣D^k

variable {D : ℤ} {q g b q' g' b' : ℕ}

theorem cut (D : ℤ) (p : 0< q) : ∃ g b : ℕ, Cut D q g b := by
  obtain ⟨g,b,e,c,k,u⟩ := separate D.natAbs q p
  refine ⟨g,b,e,?_,?_,?_,k,?_⟩
  · exact Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at e;omega)
  · exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at e;omega)
  · simpa [Int.isCoprime_iff_nat_coprime] using c
  · simpa [Int.natCast_dvd,Int.natAbs_pow] using u

theorem Cut.int_eq (x : Cut D q g b) : (g:ℤ)*b=q := by exact_mod_cast x.eq

theorem Cut.bcop (x : Cut D q g b) {E : ℤ} (e : IsCoprime D E) : IsCoprime (b:ℤ) E := by
  obtain ⟨k,d⟩ := x.power
  exact supported d e

theorem Cut.next (x : Cut D q g b) (y : Cut D q' g' b') (r : q∣q') :
    (g:ℤ)∣(g':ℤ) ∧ (b:ℤ)∣(b':ℤ) := by
  have s := Int.natCast_dvd_natCast.mpr r
  rw [←x.int_eq,←y.int_eq] at s
  exact ⟨(y.bcop x.dg).symm.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans s),
    (x.bcop y.dg).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans s)⟩

theorem roots {Q G B : ℕ → ℕ} (h : IsCoprime D 2) (s : ∀ j, Cut D (Q j) (G j) (B j)) :
    ∃ t : ℕ → ℤ, (∀ j, D∣t j-1) ∧ (∀ j, (B j:ℤ)∣t j^2-disc D) ∧
      ∀ i j, i≤j → t i ≡ t j [ZMOD B i] := by
  choose k u using fun j => (s j).power
  let K (j : ℕ) := ∑ i ∈ Finset.range (j+1),k i
  have up (j : ℕ) : (B j:ℤ)∣D^(K j+1) := by
    apply (u j).trans
    apply pow_dvd_pow
    unfold K
    rw [Finset.sum_range_succ]
    omega
  obtain ⟨r,z,d,w⟩ := lift h
  refine ⟨fun j => r (K j),fun j => z _,fun j => (up j).trans (d _),?_⟩
  intro i j le
  apply Int.modEq_iff_dvd.mpr
  apply (up i).trans
  apply w
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply ih.trans
    unfold K
    rw [Finset.sum_range_succ _ (j+1)]
    omega

#print axioms cut
#print axioms Cut.next
#print axioms roots

end ThreeCubesResearch.QuadLift
