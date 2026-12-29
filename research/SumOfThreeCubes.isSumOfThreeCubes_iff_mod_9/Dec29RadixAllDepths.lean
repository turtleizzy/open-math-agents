import Dec29RadixUniform

/-! Every finite initial interval admits simultaneous exact residues, even on a row failing all sufficiently late smallness tests. -/
namespace ThreeCubesResearch.Radix

variable {n D A B : ℤ} {x y : Digits 2} {k p : ℕ}

def ExactResidue (k : ℕ) (x y : Digits 2) : Prop :=
  ∃ w h : ℤ, Allowed k w ∧ ∀ r : ℕ, (2:ℤ)^r ∣ x.val r^2+w*y.val r^2-h

theorem ExactResidue.small (e : ExactResidue k x y) : Small k x y := by
  obtain ⟨w,h,c,d⟩ := e
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((k:ℤ)*(1+|w| +|h|)) (by decide : (1:ℤ)<2)
  exact ⟨r,w,h,c,d r,hr⟩

theorem Track.exactResidue (t : Track D A x) (s : Track D B y) (cop : IsCoprime D 2)
    (cb : IsCoprime D B) (cm : IsCoprime D (primorial k:ℤ)) : ExactResidue k x y := by
  let M : ℤ := primorial k
  obtain ⟨a,b,e⟩ := (show IsCoprime (M^2*B^2) (D^2) from
    (cm.symm.pow_left.mul_left cb.symm.pow_left).pow_right)
  let u := A^2+M*B^2
  let w := M-M^2*(a*u)
  have id : A^2+w*B^2=b*u*D^2 := by
    dsimp [w,u]
    linear_combination -(A^2+M*B^2)*e
  refine ⟨w,b*u,⟨-(a*u),by change w-M=_; dsimp [w];ring⟩,?_⟩
  intro j
  apply (show IsCoprime ((2:ℤ)^j) (D^2) from cop.symm.pow_left.pow_right).dvd_of_dvd_mul_left
  rw [show D^2*(x.val j^2+w*y.val j^2-b*u) =
    (D^2*x.val j^2-A^2)+w*(D^2*y.val j^2-B^2) by linear_combination id]
  exact dvd_add (by simpa using t.square j) (dvd_mul_of_dvd_right (by simpa using s.square j) _)

theorem large_test (hp : p.Prime) (h : ∀ K : ℕ, ∃ k ≥ K, Small k x y) : Test p x y := by
  intro H _
  obtain ⟨k,hk,r,w,v,ok,d,lt⟩ := h (p+H.natAbs)
  refine ⟨r,1,w,v,ok.weights hp (by omega),by simpa using d,?_⟩
  rw [abs_one]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show H ≤ k by omega)
    (add_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (abs_nonneg _))) lt

theorem finite_exact (nz : n≠0) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (K : ℕ) :
    ∃ x y z : Digits 2, Strong x y z n ∧
      (∀ k ≤ K, ExactResidue k x y) ∧ ∃ J : ℕ, ∀ k ≥ J, ¬ Small k x y := by
  obtain ⟨D,A,hD,cop,eq,cu⟩ := UniformPrimeProgressions.finite_avoidance nz hn
    (2*primorial K) (mul_ne_zero (by decide) (primorial_ne_zero _))
  have c : IsCoprime D (2*(primorial K:ℤ)) := by simpa using cop.symm
  have c2 := c.of_mul_right_left
  obtain ⟨x,y,z,hs,hx,hy,_⟩ :=
    lift (show 0 < 2 by decide) (by simpa using c2) eq (cu 0)
  refine ⟨x,y,z,hs,fun k hk => hx.exactResidue hy c2 (cu 1)
    (c.of_mul_right_right.of_isCoprime_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (primorial_dvd_primorial hk))),?_⟩
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt hD)
  have bad := mt (hx.test_iff hy hp (cu 0)).mp (not_not.mpr (Int.natCast_dvd.mpr d))
  by_contra e
  push Not at e
  exact bad (large_test hp e)

#print axioms Track.exactResidue
#print axioms large_test
#print axioms finite_exact

end ThreeCubesResearch.Radix
