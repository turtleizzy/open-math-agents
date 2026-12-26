import Dec26PellBinary

/-! Controlling cancellation at infinity using a homogeneous Bezout identity. -/
namespace ThreeCubesResearch.PellReturn
open Polynomial

variable {K : Type*} [Field K] {u v p q : K[X]} {m n : ℕ}

theorem binary_bound (h : p.natDegree ≤ n) (hu : u.natDegree ≤ v.natDegree) :
    (binary u v n p).natDegree ≤ n*v.natDegree := by
  induction n generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (show p.natDegree=0 by omega),binary_C]
    simp
  | succ n ih =>
    have hd : p.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    rw [binary_horner h]
    refine natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_))
    · rw [Nat.add_mul]
      have := ih hd
      omega
    · rw [natDegree_C,zero_add,natDegree_pow]

theorem binary_mod (hp : p.natDegree=n) (hpn : p ≠ 0) (hc : IsCoprime u v) :
    IsCoprime (binary u v n p) v := by
  induction n generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero hp
    have hunit : IsUnit p := by
      rw [he] at hpn ⊢
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hpn))
    have hb : binary u v 0 p=p := by
      conv_lhs => rw [he,binary_C,pow_zero,mul_one]
      exact he.symm
    rw [hb]
    obtain ⟨a,ha⟩ := hunit.exists_left_inv
    exact ⟨a,0,by rw [ha,zero_mul,add_zero]⟩
  | succ n ih =>
    have hdx : p.divX.natDegree=n := by rw [natDegree_divX_eq_natDegree_tsub_one,hp]; omega
    have hn : p.divX ≠ 0 := by
      intro e
      have hm := X_mul_divX_add p
      simp only [e,mul_zero,zero_add] at hm
      rw [←hm,natDegree_C] at hp
      omega
    rw [binary_horner hp.le,pow_succ,←mul_assoc]
    exact (hc.mul_left (ih hdx hn)).add_mul_right_left _

theorem binary_ne_zero (hp : p ≠ 0) (hc : IsCoprime u v)
    (h : 0 < max u.natDegree v.natDegree) : binary u v p.natDegree p ≠ 0 := by
  by_cases hd : v.natDegree < u.natDegree
  · exact (binary_full rfl hp hd hc).2.2
  have hv := binary_mod rfl hp hc
  intro he
  obtain ⟨a,b,hb⟩ := hv
  rw [he,mul_zero,zero_add] at hb
  have hl := natDegree_le_of_dvd (show v ∣ (1:K[X]) from ⟨b,(mul_comm _ _).trans hb |>.symm⟩)
    one_ne_zero
  rw [natDegree_one] at hl
  omega

theorem binary_no_drop (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : IsCoprime p q) (hu : u.natDegree ≤ v.natDegree) :
    n*v.natDegree ≤ max (binary u v n p).natDegree (binary u v n q).natDegree := by
  obtain ⟨a,b,he⟩ := hc
  let k := max a.natDegree b.natDegree
  have ha : a.natDegree ≤ k := le_max_left _ _
  have hb : b.natDegree ≤ k := le_max_right _ _
  have ht := congrArg (binary u v (k+n)) he
  rw [binary_add,binary_mul ha hp,binary_mul hb hq,binary_one] at ht
  have ha' := binary_bound ha hu
  have hb' := binary_bound hb hu
  have he' := (natDegree_add_le (binary u v k a * binary u v n p)
    (binary u v k b * binary u v n q)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  rw [ht,natDegree_pow,Nat.add_mul] at he'
  omega

end ThreeCubesResearch.PellReturn
