import Dec30IXBridgeSize

/-! A finite test for propagation of a linear law. -/
namespace ThreeCubesResearch.IX.Bridge

set_option maxHeartbeats 500000

variable {B P Q a S T H X Y d A V d' A' V' G K M : ℤ}

/-- A finite form of the linear crossing argument. X and Y bound
the coefficient sizes at the two ends. The hypothesis 'price'
is only used with a coprime divisor equal to one. -/
theorem bridge (h : Pair B P Q a S T d A V d' A' V')
    (bp : 0 < B) (pp : 0 < P) (qp : 0 < Q) (hp : 0 < H)
    (hg : G ≠ 0) (hm : B*Q ∣ K-G*S)
    (hl : |A*G-d*K| < B) (hr : |A'*G-d'*P*K| < B*P*Q)
    (hd : |H*d| ≤ X) (ha : |A| ≤ X) (hv : |V| ≤ X)
    (hd' : |P*H*d'| ≤ Y) (ha' : |A'| ≤ Y) (hv' : |V'| ≤ Y)
    (fee : (P+|a|+Q)*X*Y ≤ B*P*Q*M)
    (price : ∀ g k : ℤ, 0 < g → B ∣ k-g*S → M < max (H*g) |k|) :
    d*A' = P*d'*A ∧ d*V' = a*d'*A+Q*d'*V := by
  have e := agree h hg hm hl hr
  refine ⟨e, ?_⟩
  by_contra t
  obtain ⟨g,k,hg',m,c⟩ := change h bp pp qp hp e hd ha hv hd' ha' hv' t
  have hcost := mul_lt_mul_of_pos_left (price g k hg' m) (show 0 < B*P*Q by positivity)
  exact (not_lt.mpr (c.trans fee)) hcost

/-- The two cross-products imply equality of the laws on every
integer direction in the second frame. -/
theorem everywhere (e : d*A' = P*d'*A) (v : d*V' = a*d'*A+Q*d'*V) (i j : ℤ) :
    d*(i*A'+j*V')=d'*((P*i+a*j)*A+(Q*j)*V) := by
  linear_combination i*e+j*v

#print axioms bridge
#print axioms everywhere

end ThreeCubesResearch.IX.Bridge
