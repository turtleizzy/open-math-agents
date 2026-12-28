import Dec27IDGridInput

/-! Bounding the two fixed coordinates against the product of the cube divisors. -/
namespace ThreeCubesResearch.CubeFactor.Grid.Pair

variable {n T D d R : ℤ} {p : ℕ}

def constant (n : ℤ) := 8^207*|n|^31*bound (target n)^2

theorem constant_one (hn : n≠0) : 1≤constant n := by
  have hB := bound_one (scaled hn)
  have h : 0<constant n := by unfold constant;positivity
  omega

theorem Input.outer (h : Input n T D R p) :
    ∃ d : ℤ, n*d=n-243*T^3 ∧ 1≤d ∧ IsCoprime d (42*n) ∧
      (d:ZMod p)=1 ∧ |T|^3≤|n| *d := by
  obtain ⟨b,hb⟩ := h.multiple
  let d := 1-243*42*b*T^2
  have hn : n*d=n-243*T^3 := by
    unfold d
    linear_combination 243*T^2*hb
  have hneg := h.opposite
  rw [hb,show n*(42*n*b)=42*n^2*b by ring] at hneg
  have hb₀ : b≤0 := by by_contra! hc; exact (not_lt_of_ge (by positivity)) hneg
  have hd₀ : 1≤d := by unfold d; nlinarith [mul_nonpos_of_nonpos_of_nonneg hb₀ (sq_nonneg T)]
  refine ⟨d,hn,hd₀,?_,?_,?_⟩
  · refine ⟨1,243*42*b^2*T,?_⟩
    unfold d
    linear_combination -(243*42*b*T)*hb
  · simp [d,h.center]
  have he : 243*|T|^3=|n| *(d-1) := by
    have e : -243*T^3=n*(d-1) := by linear_combination -hn
    apply_fun abs at e
    rw [abs_mul,abs_mul n,abs_pow,abs_of_nonneg (by omega : 0≤d-1)] at e
    norm_num at e
    exact e
  nlinarith [abs_nonneg n,pow_nonneg (abs_nonneg T) 3]

theorem Input.compare (h : Input n T D R p) (hd : 1≤d) (he : |T|^3≤|n| *d) :
    (8*|T| *d)^207≤constant n*(d*D)^238 := by
  have hD := h.positive
  have hn : n≠0 := by intro e; have ho:=h.opposite; simp [e] at ho
  have hB := bound_one (scaled hn)
  calc
    _ = 8^207 * (|T|^3)^31 * (|T|^57)^2 * d^207 := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_assoc (8^207) (|T|^_) (|T|^_),← pow_add]
    _ ≤ 8^207 * (|n| *d)^31 * (bound (target n)*D^119)^2 * d^207 := by
      gcongr
      exact h.size
    _ = constant n * (d*D)^238 := by
      unfold constant
      rw [mul_pow,mul_pow (bound _),mul_pow d,← pow_mul]
      rw [show d^238=d^31*d^207 by rw [←pow_add]]
      rw [show 119*2=(238:ℕ) by decide]
      simp only [mul_assoc,mul_comm,mul_left_comm]

theorem Input.height (h : Input n T D R p) (hd : 1≤d) (he : |T|^3≤|n| *d)
    (t : ℤ) (ht : 0≤t) (hu : t≤8*d) :
    |T*t|^207≤constant n*(d*D)^238 := by
  apply le_trans _ (h.compare hd he)
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg ht,mul_comm 8,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

#print axioms constant_one
#print axioms Input.outer
#print axioms Input.compare
#print axioms Input.height

end ThreeCubesResearch.CubeFactor.Grid.Pair
