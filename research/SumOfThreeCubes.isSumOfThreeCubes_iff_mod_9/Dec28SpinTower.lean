import Dec28SpinSupply
import Dec28SpinCorrect

/-! Both integer quadratics solved exactly, with a single determinant for every power of a growing prime. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra
open ResidualTransfer (Rel)

theorem tower {n : ℤ} (hn : n ≠ 0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (m P : ℕ) (hm : 0 < m) :
    ∃ (q : ℕ) (k : ℤ), P+6*m+n.natAbs < q ∧ q.Prime ∧ q%3=2 ∧
      (q:ℤ) ∣ k ∧ k ∣ 2*q ∧ ∀ j : ℕ, ∃ L h u v : Eis,
        ∀ U : Eis, Rel (3*k*((m:ℤ)*q^j)) U u →
          ∃ X : Eis, Rel ((m:ℤ)*q^j) X L ∧ Marked n ((m:ℤ)*q^j) k X h U v := by
  obtain ⟨q,k,hl,hp,hq,hd,hk,hs⟩ := prime_supply hn ha m P hm
  refine ⟨q,k,hl,hp,hq,hd,hk,?_⟩
  intro j
  obtain ⟨L,h,u,v,e,hc⟩ := hs j
  obtain ⟨H,V,_,_,t⟩ := strengthen e hc
  exact ⟨L,H,u,V,t⟩

theorem uniform_determinant {n : ℤ} (hn : n ≠ 0)
    (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (m P : ℕ) (hm : 0 < m) :
    ∃ (q : ℕ) (k : ℤ), P+6*m+n.natAbs < q ∧ q.Prime ∧ q%3=2 ∧
      (q:ℤ) ∣ k ∧ k ∣ 2*q ∧ ∀ j : ℕ, ∃ L h u v : Eis, Marked n ((m:ℤ)*q^j) k L h u v := by
  obtain ⟨q,k,hl,hp,hq,hd,hk,hs⟩ := tower hn ha m P hm
  refine ⟨q,k,hl,hp,hq,hd,hk,?_⟩
  intro j
  obtain ⟨_,h,u,v,t⟩ := hs j
  obtain ⟨X,_,e⟩ := t u (Rel.refl _)
  exact ⟨X,h,u,v,e⟩

#print axioms tower
#print axioms uniform_determinant

end ThreeCubesResearch.Spin
