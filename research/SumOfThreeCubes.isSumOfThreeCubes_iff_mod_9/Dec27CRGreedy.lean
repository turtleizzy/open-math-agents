import Dec27CRGreedyLift
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Short solutions of diagonal cubic congruences by three successive
unit-cube lifts. At p = 2 modulo 3, the exponent 9/19 holds for any unit
target and unit coefficients, in an arbitrary translated box. -/

namespace ThreeCubesResearch.CubicReturn.Greedy

variable {p j : ℕ} {n a b c : ℤ}

/-- The actual order of the residual is 19j. -/
theorem weighted_exact (hp : p.Prime) (hi : p%3=2)
    (hn : (n:ZMod p)≠0) (ha : (a:ZMod p)≠0)
    (hb : (b:ZMod p)≠0) (hc : (c:ZMod p)≠0)
    (hj : 0<j) (u v w : ℤ) :
    ∃ x y z t : ℤ,
      n=a*x^3+b*y^3+c*z^3+(p:ℤ)^(19*j)*t ∧ (t:ZMod p)≠0 ∧
      |x-u| ≤ (p:ℤ)^(9*j) ∧ |y-v| ≤ (p:ℤ)^(9*j) ∧ |z-w| ≤ (p:ℤ)^(9*j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P := (p:ℤ)^j
  have hP : 0<P := pow_pos (by exact_mod_cast hp.pos) j
  have block (i : ℕ) : (p:ℤ)^(i*j)=P^i := by rw [Nat.mul_comm,pow_mul]
  obtain ⟨x,m,ex,hm,hx⟩ := lift hi ha hn (by omega : 0<9*j) (by decide : (0:ℤ)<1) u
  obtain ⟨r,l,er,hl,hr⟩ := lift hi hb hm (by omega : 0<6*j) (pow_pos hP 3) v
  obtain ⟨s,t,es,ht,hs⟩ := lift hi hc hl (by omega : 0<4*j) (pow_pos hP 5) w
  simp only [one_mul,block] at ex er es hx hr hs ⊢
  refine ⟨x,P^3*r,P^5*s,t,?_,ht,hx,?_,?_⟩
  · rw [ex,er,es]
    ring
  · exact hr.trans_eq (by ring)
  · exact hs.trans_eq (by ring)

theorem weighted (hp : p.Prime) (hi : p%3=2) (h : ¬ (p:ℤ) ∣ n*a*b*c)
    (hj : 0<j) (u v w : ℤ) :
    ∃ x y z : ℤ, a*x^3+b*y^3+c*z^3 ≡ n [ZMOD (p:ℤ)^(19*j)] ∧
    |x-u| ≤ (p:ℤ)^(9*j) ∧ |y-v| ≤ (p:ℤ)^(9*j) ∧ |z-w| ≤ (p:ℤ)^(9*j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simp only [Int.cast_mul,mul_ne_zero_iff] at h
  obtain ⟨⟨⟨hn,ha⟩,hb⟩,hc⟩ := h
  obtain ⟨x,y,z,t,eq,_,small⟩ := weighted_exact hp hi hn ha hb hc hj u v w
  exact ⟨x,y,z,Int.modEq_iff_dvd.mpr ⟨t,by omega⟩,small⟩

theorem short (hp : p.Prime) (hi : p%3=2) (h : ¬ (p:ℤ) ∣ n) (hj : 0<j) :
    ∃ x y z : ℤ, x^3+y^3+z^3 ≡ n [ZMOD (p:ℤ)^(19*j)] ∧
    |x| ≤ (p:ℤ)^(9*j) ∧ |y| ≤ (p:ℤ)^(9*j) ∧ |z| ≤ (p:ℤ)^(9*j) := by
  simpa using weighted (a:=1) (b:=1) (c:=1) (n:=n) hp hi (by simpa using h) hj 0 0 0

theorem all_targets (n : ℤ) (N : ℕ) :
    ∃ p : ℕ, N<p ∧ p.Prime ∧ p%3=2 ∧ ∀ j : ℕ, 0<j →
      ∃ x y z : ℤ, x^3+y^3+z^3 ≡ n [ZMOD (p:ℤ)^(19*j)] ∧
      |x| ≤ (p:ℤ)^(9*j) ∧ |y| ≤ (p:ℤ)^(9*j) ∧ |z| ≤ (p:ℤ)^(9*j) := by
  obtain ⟨p,gt,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max N n.natAbs)
    (by decide : (3:ℕ)≠0) (by exact ⟨-1,1,by norm_num⟩ : IsCoprime (2:ℤ) (3:ℕ))
  unfold Int.ModEq at he
  have hi : p%3=2 := by omega
  refine ⟨p,by omega,hp,hi,?_⟩
  intro j hj
  by_cases h : n=0
  · subst n
    refine ⟨0,0,0,?_⟩
    simp [Int.ModEq,pow_nonneg (Int.natCast_nonneg p)]
  apply short hp hi _ hj
  intro hd
  have d : p∣n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have := Nat.le_of_dvd (by omega) d
  omega

#print axioms weighted_exact
#print axioms weighted
#print axioms short
#print axioms all_targets
end ThreeCubesResearch.CubicReturn.Greedy
