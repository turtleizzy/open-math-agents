import Mathlib

/-! The arithmetic of the critical Gauss faces, propagation between
directions, and ingredients for the box bound. The valuation geometry and
the counting estimates are on paper in Dec29AGIFlex.md. -/

namespace ThreeCubesResearch.AGI.Flex

set_option maxHeartbeats 1000000

/-- The numerator and denominator can both have changes of slope. -/
theorem critical {e s r i j v m : ℤ}
    (he : ¬ 3 ∣ e) (hs : 0 < s)
    (h : e*s = 3*(v*s+(i-j)*r)) (hm : s*m = 3*(j-i)) :
    3 ∣ s ∧ ¬ 3 ∣ m ∧ e = 3*v-m*r := by
  have h3 : Prime (3 : ℤ) := by norm_num
  have hval : e = 3*v-m*r := by
    apply mul_right_cancel₀ (show s ≠ 0 by omega)
    linear_combination h + r*hm
  refine ⟨(h3.dvd_or_dvd (show 3 ∣ e*s from ⟨_,h⟩)).resolve_left he,?_,hval⟩
  rintro ⟨a,ha⟩
  exact he ⟨v-a*r,by rw [hval,ha]; ring⟩

theorem sumZero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {x y z : K}
    (h : x^3+y^3+z^3=0) (hs : x+y+z=0) : x=0 ∨ y=0 ∨ z=0 := by
  have hxyz : 3*(x*y*z)=0 := by
    linear_combination h-(x^2+y^2+z^2-x*y-y*z-z*x)*hs
  simpa [mul_eq_zero,or_assoc] using (mul_eq_zero.mp hxyz).resolve_left h3

section Groups

variable {G : Type*} [AddCommGroup G]

def Away (x : G) := ∃ k : ℕ, ¬ 3 ∣ k ∧ k • x = 0

theorem away_zero : Away (0:G) := ⟨1,by decide,by simp⟩

theorem Away.add {x y : G} (hx : Away x) (hy : Away y) : Away (x+y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  refine ⟨a*b,fun h => (Nat.prime_three.dvd_mul.mp h).elim ha hb,?_⟩
  rw [smul_add, mul_smul a b y, hy, smul_zero, add_zero, mul_comm, mul_smul,hx,smul_zero]

theorem Away.neg {x : G} (hx : Away x) : Away (-x) := by
  obtain ⟨k,hk,hx⟩ := hx
  exact ⟨k,hk,by rw [smul_neg,hx,neg_zero]⟩

theorem Away.smul {x : G} (hx : Away x) (k : ℕ) : Away (k • x) := by
  obtain ⟨m,hm,hx⟩ := hx
  exact ⟨m,hm,by rw [← mul_smul, mul_comm, mul_smul,hx,smul_zero]⟩

theorem Away.of_smul {x : G} {k : ℕ} (hx : Away (k • x)) (hk : ¬ 3 ∣ k) : Away x := by
  obtain ⟨m,hm,hx⟩ := hx
  exact ⟨m*k,fun h => (Nat.prime_three.dvd_mul.mp h).elim hm hk,by rw [mul_smul,hx]⟩

theorem Away.flex {x : G} (hx : Away x) (h3 : (3 : ℕ) • x = 0) : x = 0 := by
  obtain ⟨m,hm,hx⟩ := hx
  have hmod : (m % 3) • x = 0 := by
    calc
      _ = (m%3+m/3*3) • x := by rw [add_smul,mul_smul,h3,smul_zero,add_zero]
      _ = 0 := by rw [show m%3+m/3*3=m by omega,hx]
  rcases (show m%3=1 ∨ m%3=2 by omega) with h|h
  · simpa [h] using hmod
  · rw [h] at hmod
    rw [two_nsmul] at hmod
    simpa [three_nsmul,hmod] using h3

theorem Away.sum {ι : Type*} (s : Finset ι) (f : ι → G)
    (hf : ∀ i ∈ s, Away (f i)) : Away (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (away_zero (G:=G))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

/-- Each isolated face has this relation after pushing the intersection
divisor to the plane Fermat cubic. The third term is three times the
sum of the extra intersections, with multiplicities. -/
def Face (P Q : G) :=
  ∃ (m l : ℕ) (R : G), 3 ∣ m+l ∧ ¬ 3 ∣ l ∧ Away ((3 : ℕ) • R) ∧
    m • P + l • Q + (3 : ℕ) • R = 0

theorem Face.propagate {P Q O : G} (h : Face P Q) (ho : (3 : ℕ) • O = 0)
    (hp : Away (P-O)) : Away (Q-O) := by
  obtain ⟨m,l,R,⟨k,hk⟩,hl,hR,h⟩ := h
  have hsum : m • O + l • O = 0 := by
    rw [← add_smul,hk,mul_comm,mul_smul,ho,smul_zero]
  have he : l • (Q-O) = -(m • (P-O)+(3 : ℕ) • R) := by
    rw [smul_sub,smul_sub]
    abel_nf at *
    grind
  apply Away.of_smul _ hl
  rw [he]
  exact ((hp.smul m).add hR).neg

theorem chain {P Q : G} (h : Relation.ReflTransGen Face P Q)
    (hp : (3 : ℕ) • P = 0) (hq : (3 : ℕ) • Q = 0) : P=Q := by
  have h' : Away (Q-P) := by
    clear hq
    induction h with
    | refl => simpa using (away_zero (G:=G) : Away (0:G))
    | tail _ ht ih => exact ht.propagate hp ih
  exact (sub_eq_zero.mp (h'.flex (by rw [smul_sub,hp,hq,sub_zero]))).symm

end Groups

#print axioms critical
#print axioms sumZero
#print axioms Away.sum
#print axioms chain

section Counting

theorem supportDvd {a b k : ℕ} {z : ℤ} (hsq : Squarefree (a*b)) (hk : k ≠ 0)
    (h : ∀ p : ℕ, Nat.Prime p → p ≠ 3 →
      ¬3 ∣ padicValNat p (a*b^2*k^3) → (p:ℤ) ∣ z) : ((a*b : ℕ) : ℤ) ∣ 3*z := by
  by_cases hz : z = 0
  · simp [hz]
  have hab : a*b ≠ 0 := hsq.ne_zero
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hb' := hsq.squarefree_of_dvd (dvd_mul_left b a)
  rw [Int.natCast_dvd, ← Nat.factorization_le_iff_dvd hab
    (Int.natAbs_ne_zero.mpr (mul_ne_zero (by norm_num) hz))]
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hd : p ∣ a*b
    · have he := Nat.factorization_eq_one_of_squarefree hsq hp hd
      rw [he,← hp.dvd_iff_one_le_factorization
          (Int.natAbs_ne_zero.mpr (mul_ne_zero (by norm_num) hz)),← Int.natCast_dvd]
      by_cases h3 : p=3
      · subst p
        exact dvd_mul_right (3:ℤ) _
      have hn : ¬3 ∣ padicValNat p (a*b^2*k^3) := by
        have hlt := (Nat.squarefree_iff_factorization_le_one hb).mp hb' p
        rw [← Nat.factorization_def _ hp,show a*b^2*k^3=(a*b)*b*k^3 by ring,
          Nat.factorization_mul (mul_ne_zero hab hb) (pow_ne_zero _ hk),
          Nat.factorization_mul hab hb,Nat.factorization_pow]
        simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
        omega
      exact dvd_mul_of_dvd_right (h p hp h3 hn) _
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [(Nat.factorization_eq_zero_iff (a*b) p).mpr (Or.inl hp)]
    exact Nat.zero_le _

theorem boxCubic (x y z S Z U k a b : ℤ)
    (hs : a*b*S = 3*(x+y)) (hz : a*b*Z = 3*z) (hu : U = x-y) (hab : a*b ≠ 0)
    (hf : x^3+y^3+z^3=a*b^2*k^3) :
    (a*b)^2*(S^3+4*Z^3)+27*S*U^2 = 108*b*k^3 := by
  rw [hu]
  apply mul_left_cancel₀ hab
  linear_combination 108*hf +
    ((a*b*S)^2+3*(x+y)*(a*b*S)+9*(x+y)^2+27*(x-y)^2)*hs +
    4*((a*b*Z)^2+3*z*(a*b*Z)+9*z^2)*hz

theorem shear (U L : ℤ) (hL : 0 < L) :
    ∃ j : ℤ, 0 ≤ U-j*L ∧ U-j*L < L ∧ |j| * L ≤ |U|+L := by
  have he : U-U/L*L=U%L := by
    have h := Int.emod_add_mul_ediv U L
    rw [mul_comm L] at h
    omega
  have hm := Int.emod_nonneg U hL.ne'
  have hl := Int.emod_lt_of_pos U hL
  refine ⟨U/L,by omega,by omega,?_⟩
  rw [← abs_of_pos hL, ← abs_mul]
  rw [abs_of_pos hL]
  have h1 := le_abs_self U
  have h2 := neg_le_abs U
  apply abs_le.mpr
  omega

theorem shearRecover (U L j : ℤ) : U-j*L+j*L = U := sub_add_cancel _ _

theorem exponentBalance (X A B : ℚ) :
    (2*X-A/3-2*B/3)*(16/23)+(12*X/7+16*A/21+11*B/21)*(7/23)
       = 44*X/23-7*B/23 := by ring

end Counting

#print axioms supportDvd
#print axioms boxCubic
#print axioms shear
#print axioms exponentBalance

end ThreeCubesResearch.AGI.Flex
