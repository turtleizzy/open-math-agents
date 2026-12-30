import Dec30PellGridPair

/-! A prime factor of the period belonging to just one site supplies a full subgroup of that order. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed.Split
variable {p : ℕ} [Fact p.Prime] {s : Seed n P} {r : ZMod p} (g : s.Split p r)

include g in
theorem full_period : s.Period p (p-1) := by
  have b : s.lambda r≠0 := left_ne_zero_of_mul ((s.inverse _ g.rr).symm ▸ one_ne_zero)
  exact s.period_of_root _ g.rr (mul_ne_zero g.good.two g.rn) (ZMod.pow_card_sub_one_eq_one b)

include g in
theorem traverse {l e M : ℕ} (hl : Nat.Prime l) (prod : e*l=p-1)
    (ex : s.lambda r^e≠1) (cop : Nat.Coprime l M)
    {x : ZMod p} (xn : x≠0) :
    ∃ j : ℕ, x^e=(s.lambda r^M)^j := by
  let : Fact (Nat.Prime l) := ⟨hl⟩
  let : NeZero l := ⟨hl.ne_zero⟩
  have b : s.lambda r≠0 := left_ne_zero_of_mul ((s.inverse _ g.rr).symm ▸ one_ne_zero)
  have f : (s.lambda r^e)^l=1 := by rw [←pow_mul,prod,ZMod.pow_card_sub_one_eq_one b]
  have a : IsPrimitiveRoot (s.lambda r^e) l := by
    rw [← orderOf_eq_prime f ex]
    exact IsPrimitiveRoot.orderOf _
  have t : (x^e)^l=1 := by rw [←pow_mul,prod,ZMod.pow_card_sub_one_eq_one xn]
  obtain ⟨j,_,hj⟩ := (a.pow_of_coprime M cop.symm).eq_pow_of_pow_eq_one t
  exact ⟨e*j,by rw [← hj,← pow_mul,← pow_mul,← pow_mul]; ring_nf⟩

theorem select {t : ℤ} {l e M : ℕ} (hl : Nat.Prime l) (prod : e*l=p-1)
    (ex : s.lambda r^e≠1) (cop : Nat.Coprime l M)
    (h : ∃ x : ZMod p, x≠0 ∧ g.Pair t (x^e*g.start)) :
    ∃ j : ℕ, s.Hit p t (M*j) := by
  obtain ⟨x,xn,hit⟩ := h
  obtain ⟨j,hj⟩ := g.traverse hl prod ex cop xn
  exact pair_of_coset hit ⟨j,by rw [hj]⟩

#print axioms full_period
#print axioms traverse
#print axioms select
end Seed.Split

end ThreeCubesResearch.PellGrid
