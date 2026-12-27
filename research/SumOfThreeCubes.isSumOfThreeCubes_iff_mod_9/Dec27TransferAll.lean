import Dec27TransferFixed
import Dec27CRWhole

/-! A cofactor matching modulo an arbitrary integer, uniform in the height of the cube base. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def CongruentFactors (n : ℤ) :=
  ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ P M : ℕ, 0<M →
    ∃ d : ℤ, 0<d ∧ ∀ L : ℤ, ∃ Y X Z : ℤ, L<Y ∧
      Y^3-s*n=d*(X^2-X*Z+Z^2) ∧ X+Z ≡ d [ZMOD M] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣Y^3-s*n → P<p ∧ p%3=1

theorem zero_case : CongruentFactors 0 := by
  refine ⟨1,Or.inl rfl,?_⟩
  intro P M hm
  refine ⟨1,by decide,?_⟩
  intro L
  obtain ⟨p,hp,pr,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max P L.natAbs)
    (by positivity : 3*M≠0) (show IsCoprime (1:ℤ) ((3*M:ℕ):ℤ) from ⟨1,0,by ring⟩)
  push_cast at he
  have e := he.of_mul_right M
  have h3 : p%3=1 := by unfold Int.ModEq at e;omega
  have hl : L<(p:ℤ) := by omega
  have ht : 0<(p:ℤ) := by omega
  refine ⟨(p:ℤ)^2,(p:ℤ)^3,0,by nlinarith,by ring,?_,?_⟩
  · simpa using (he.of_mul_left 3).pow 3
  intro q hq dq
  rw [mul_zero,sub_zero,←pow_mul] at dq
  have hqp : q=p := (Nat.prime_dvd_prime_iff_eq hq pr).mp
    (hq.dvd_of_dvd_pow (by exact_mod_cast dq : q∣p^(2*3)))
  omega

theorem orient {n : ℤ} (hn : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ Level (s*n) := by
  unfold Int.ModEq at hn
  by_cases h : Level n
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  unfold Level at *
  rw [neg_one_mul]
  omega

theorem congruent_factors {n : ℤ} (hn : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    CongruentFactors n := by
  by_cases ne : n=0
  · exact ne.symm ▸ zero_case
  obtain ⟨s,hs,h⟩ := orient hn
  refine ⟨s,hs,?_⟩
  intro P M hm
  obtain ⟨Q,N,le,dv,r⟩ := enlarge (mul_ne_zero (show s≠0 by omega) ne) P M hm
  obtain ⟨d,hd,w⟩ := fixed_cofactor r h
  refine ⟨d,hd.pos,?_⟩
  intro L
  obtain ⟨Y,hy,C,e⟩ := w L
  refine ⟨Y,C.re,C.im,hy,by rw [←norm_formula];exact e.eq,
    e.mark.of_dvd (by exact_mod_cast dv),?_⟩
  intro p hp dp
  obtain ⟨gt,sp,_⟩ := e.input.residual.prime p hp dp
  exact ⟨le.trans_lt gt,sp⟩

#print axioms congruent_factors

end ThreeCubesResearch.ResidualTransfer
