import Dec28SpinError
import Dec28SpinTower

/-! Recovering integer triples and the exact obstruction to simultaneous approximation. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra SumOfThreeCubes
open ResidualTransfer (Rel)

variable {n m k : ℤ} {L h u v : Eis}

theorem Marked.extract (p : Marked n (9*m) k L h u v) (hn : n≠0) :
    ∃ x y z t : ℤ, x^3+y^3+z^3=n+m*t ∧ x+y+z=total n L h u v ∧ L=ell x y z ∧
      error n L (detForm n L h u v) = 9*m*t := by
  obtain ⟨t,ht⟩ := error_divides (n:=n) (L:=L) p.2.2.1
  have e := trace_error hn p.1 p.2.1
  dsimp only at e
  have hh : (total n L h u v)^3+6*L.norm*total n L h u v+traceCube L = 9*(n+m*t) := by
    linear_combination e+ht
  obtain ⟨x,y,z,h1,h2,h3⟩ := recover hh
  exact ⟨x,y,z,t,h1.symm,h2.symm,h3,ht⟩

theorem Marked.small (p : Marked n (9*m) k L h u v) (hn : n≠0)
    (hs : |error n L (detForm n L h u v)| < 9*m) : IsSumOfThreeCubes n := by
  apply recover_error hn p.1 p.2.1
  rw [← error_polar]
  have hd := error_divides (n:=n) (L:=L) p.2.2.1
  by_cases e : error n L (detForm n L h u v)=0
  · rw [e,mul_zero]
  · exfalso
    apply not_le.mpr hs
    apply Int.le_of_dvd (abs_pos.mpr e)
    rcases le_total 0 (error n L (detForm n L h u v)) with h₀ | h₀
    · rwa [abs_of_nonneg h₀]
    · rwa [abs_of_nonpos h₀, dvd_neg]

theorem admissible_iff_uniform (hn : n ≠ 0) :
    (¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      ∀ m P : ℕ, 0 < m →
        ∃ (q : ℕ) (k : ℤ), P+6*m+n.natAbs < q ∧ q.Prime ∧ q%3=2 ∧
          (q:ℤ) ∣ k ∧ k ∣ 2*q ∧ ∀ j : ℕ, ∃ L h u v : Eis,
            Marked n ((m:ℤ)*q^j) k L h u v := by
  refine ⟨fun ha => uniform_determinant hn ha,?_⟩
  intro he
  obtain ⟨q,k,_,_,_,_,_,hs⟩ := he 81 0 (by decide)
  obtain ⟨L,h,u,v,p⟩ := hs 0
  norm_num at p
  obtain ⟨x,y,z,t,ht,_⟩ := Marked.extract (m:=9) p hn
  have e := mod_9_of_isSumOfThreeCubes (n+9*t) ⟨x,y,z,ht.symm⟩
  unfold Int.ModEq at *
  omega

#print axioms Marked.extract
#print axioms Marked.small
#print axioms admissible_iff_uniform

end ThreeCubesResearch.Spin
