import Dec29FiniteDiffRoots

/-! A recurrence for the first nonzero term of the successive differences. -/
namespace ThreeCubesResearch.FiniteDiff

variable {R : Type} [CommRing R]
variable {f : ℕ → R} {A B C s : R}

theorem affine (B D : R) (f : ℕ → R) (k i : ℕ) :
    diff k (fun j => (B+D*j) * inc f j) i =
    (B+D*(i+k:ℕ)) * diff (k+1) f i + k*D*diff k f i := by
  induction k generalizing i with
  | zero => simp [diff]
  | succ k ih =>
    change diff k _ (i+1) - diff k _ i = _
    rw [ih,ih]
    change _ = _*(diff (k+1) f (i+1) - diff (k+1) f i) + _
    have he : diff k f (i+1) = diff (k+1) f i + diff k f i := by
      rw [diff,inc]
      ring
    rw [he]
    push_cast
    ring

theorem recurrence (e : ∀ i : ℕ, A*(f i)^2 = B + s*C*i)
    (h : ∀ i, IsUnit (A*(f (i+1)+f i))) (k : ℕ) :
    ∃ z, 2*(B+s*C*k)*diff (k+1) f 0 =
      (1-2*(k:R))*s*C*diff k f 0 + s^(k+2)*z := by
  have he : (fun i => 2*((B+s*C*i)*inc f i) + A*(f i*(inc f i * inc f i))) =
      (fun i : ℕ => s*C*f i) := by
    funext i
    have hi := e (i+1)
    push_cast at hi
    unfold inc
    linear_combination f i*(hi-e i) - 2*(f (i+1)-f i)*e i
  have ht := congrArg (fun g => diff k g 0) he
  rw [diff_add,diff_mul,affine,diff_mul k (s*C),zero_add] at ht
  obtain ⟨z,hz⟩ := smooth_error e h k 0
  exact ⟨-z,by linear_combination ht-hz⟩

def oddFactors : ℕ → ℤ
  | 0 => 1
  | k+1 => (1-2*(k:ℤ))*oddFactors k

theorem leading (e : ∀ i : ℕ, A*(f i)^2 = B + s*C*i)
    (h : ∀ i, IsUnit (A*(f (i+1)+f i))) (hf : ∀ i, IsUnit (f i))
    (ha : IsUnit A) (hc : IsUnit C) (h2 : IsUnit (2:R)) (k : ℕ) :
    ∃ a b z : R, IsUnit a ∧ IsUnit b ∧
      a*diff k f 0 = b*(oddFactors k:R)*s^k + s^(k+1)*z := by
  induction k with
  | zero => exact ⟨1,f 0,0,isUnit_one,hf 0,by simp [oddFactors,diff]⟩
  | succ k ih =>
    obtain ⟨a,b,z,ua,ub,hk⟩ := ih
    obtain ⟨w,hw⟩ := recurrence e h k
    have u : IsUnit (2*(B+s*C*k)) := by
      rw [←e k]
      exact h2.mul (ha.mul ((hf k).pow _))
    refine ⟨a*(2*(B+s*C*k)),b*C,a*w+(1-2*(k:R))*C*z,ua.mul u,ub.mul hc,?_⟩
    rw [oddFactors]
    push_cast
    linear_combination a*hw + (1-2*(k:R))*s*C*hk

#print axioms leading

end ThreeCubesResearch.FiniteDiff
