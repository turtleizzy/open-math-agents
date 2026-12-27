import Dec27CRWholeDirection

/-! Exact split prime allocation for the wholly split construction. -/

namespace ThreeCubesResearch.CRSplit.Whole

variable {p k : ℕ} {m ℓ K B C D t z a j u : ℤ}

theorem Chart.side_product (c : Chart m ℓ 1 K B C D t z) (hj : (p:ℤ)^k∣j^2+3) :
    side m K B z t j * side m K B z t (-j) ≡
      (m^2*z^3-ℓ)*(4*B) [ZMOD (p:ℤ)^k] := by
  have h := c.identity
  simp only [one_pow,mul_one,one_mul] at h
  have eq : (m^2*z^3-ℓ)*(4*B)-side m K B z t j*side m K B z t (-j) =
      (j^2+3)*(m*t*(z-K))^2 := by
    unfold side
    linear_combination h
  rw [Int.modEq_iff_dvd,eq]
  exact dvd_mul_of_dvd_left hj _

theorem Direction.exact (hp : p.Prime) (hs : p%3=1)
    (c : Chart m ℓ 1 K B C D t z) (hu : ¬(p:ℤ)∣u)
    (d : Direction m ℓ K B z t p a j ((p:ℤ)^k*u) k) :
    ExactPower p k (m^2*z^3-ℓ) ∧
    ∀ J : ℤ, J ≡ j [ZMOD p] → (p:ℤ)^(k+1) ∣ J^2+3 →
      ExactPower p k (side m K B z t J) ∧ ¬(p:ℤ) ∣ side m K B z t (-J) := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (ExactPower.unit hp hu k).congr d.value
  refine ⟨he,?_⟩
  intro J e hJ
  have ne : ¬(p:ℤ) ∣ side m K B z t (-J) := by
    apply mt _ d.right
    exact (((e.neg.mul_right (m*t*(z-K))).add_left (2*B+3*m^2*K^2*(z-K)))).dvd_iff.mp
  have h4 : (4:ZMod p)≠0 := by
    rw [show (4:ZMod p)=2^2 by ring]
    exact pow_ne_zero _ (prime_two_three hp (split_gt hp hs)).1
  have cop : IsCoprime (p:ℤ) (4*B) := by
    apply cp_cast hp
    push_cast
    exact mul_ne_zero h4 (cast_ne d.denom)
  exact ⟨(ExactPower.mul_iff (cp_cast hp (cast_ne ne))).mp
    (((ExactPower.mul_iff cop).mpr he).congr (c.side_product hJ)),ne⟩

/-- For each marked prime p the user chooses a cubic root a, a conjugate
j with j² = −3 mod p, a positive order e and a unit u. The first nonzero
digit of the residual at p is u. The chosen conjugate carries the entire
order, at any compatible lift of j. -/
theorem Base.allocation (f : Base m ℓ) (M : ℕ) (T : ℕ → Prop)
    (a j u : ℕ → ℤ) (e : ℕ → ℕ)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1 ∧ ¬(p:ℤ)∣ℓ ∧ (p:ℤ)∣m^2*(a p)^3-ℓ ∧
      (p:ℤ)∣(j p)^2+3 ∧ 0<e p ∧ ¬(p:ℤ)∣u p) (L : ℤ) :
    ∃ K B C D t z : ℤ, Chart m ℓ 1 K B C D t z ∧ L<z ∧
      (∀ p : ℕ, p.Prime → p≤M → T p →
        z ≡ a p [ZMOD p] ∧
        m^2*z^3-ℓ ≡ (p:ℤ)^(e p)*u p [ZMOD (p:ℤ)^(e p+1)] ∧
        ExactPower p (e p) (m^2*z^3-ℓ) ∧
        (∀ J : ℤ, J ≡ j p [ZMOD p] → (p:ℤ)^(e p+1) ∣ J^2+3 →
          ExactPower p (e p) (side m K B z t J) ∧ ¬(p:ℤ) ∣ side m K B z t (-J))) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*z^3-ℓ → p%3=1 ∧ (p>M ∨ T p)) := by
  let b (p : ℕ) := (p:ℤ)^(e p)*u p
  obtain ⟨K,B,C,D,t,z,c,hz,d,sp⟩ := f.prescribed M T a j b e (by
    intro p hp hl ht
    obtain ⟨hs,hn,ha,hj,he,_⟩ := h p hp hl ht
    exact ⟨hs,hn,ha,hj,dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _⟩) L
  refine ⟨K,B,C,D,t,z,c,hz,?_,sp⟩
  intro p hp hl ht
  obtain ⟨hs,_,_,_,_,hu⟩ := h p hp hl ht
  have hd := d p hp hl ht
  exact ⟨hd.root,hd.value,Direction.exact hp hs c hu hd⟩

#print axioms Direction.exact
#print axioms Base.allocation

end ThreeCubesResearch.CRSplit.Whole
