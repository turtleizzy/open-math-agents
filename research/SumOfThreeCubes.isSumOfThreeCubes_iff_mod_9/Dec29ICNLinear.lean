import Dec29ICNTrace

/-! First order expansions for high prime powers over any commutative ring. -/
namespace ThreeCubesResearch.ICN
section
variable {R : Type*} [CommRing R]

theorem binomial_two (x t : R) (u : ℕ) :
    ∃ y, (1+t*x)^u=1+t*((u:R)*x+t*y) := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨y+u*x^2+t*x*y,?_⟩
    rw [pow_succ,hy,Nat.cast_succ]
    ring

theorem linear_high (r a : ℕ) (ha : 2≤a) (x : R) (i : ℕ) :
    ∃ y, (1+(r:R)^a*x)^(r^i) = 1+(r:R)^(a+i)*(x+r*y) := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := binomial_two (x+r*y) ((r:R)^(a+i)) r
    refine ⟨y+r^(a+i-2)*z,?_⟩
    rw [pow_succ r i,pow_mul,hy,hz,show a+i.succ=a+i+1 by omega,pow_succ]
    have e : (r:R)^(a+i)=r^(a+i-2)*r^2 := by rw [←pow_add,show a+i-2+2=a+i by omega]
    rw [e]
    ring

theorem linear_step (r a : ℕ) (ha : 2≤a) (x : R) (i u : ℕ) :
    ∃ y, (1+(r:R)^a*x)^(r^i*u) = 1+(r:R)^(a+i)*(u*x+r*y) := by
  obtain ⟨y,hy⟩ := linear_high r a ha x i
  obtain ⟨z,hz⟩ := binomial_two (x+r*y) ((r:R)^(a+i)) u
  refine ⟨u*y+r^(a+i-1)*z,?_⟩
  rw [pow_mul,hy,hz]
  have e : (r:R)^(a+i)=r^(a+i-1)*r := by rw [←pow_succ,show a+i-1+1=a+i by omega]
  rw [e]
  ring

theorem linear_step_mod (r a : ℕ) (ha : 2≤a) (x : R) (i u : ℕ) :
    ∃ y, (1+(r:R)^a*x)^(r^i*u) = 1+(r:R)^(a+i)*y ∧ (r:R)∣y-u*x := by
  obtain ⟨z,hz⟩ := linear_step r a ha x i u
  exact ⟨u*x+r*z,hz,⟨z,by ring⟩⟩

theorem one_unit (r a : ℕ) (ha : 1≤a) (x : R) (t : ℕ) :
    ∃ y, (1+(r:R)^a*x)^t = 1+r*y := by
  obtain ⟨y,hy⟩ := binomial_two x ((r:R)^a) t
  rw [hy]
  exact ⟨r^(a-1)*(t*x+(r:R)^a*y),by rw [←mul_assoc,←pow_succ',show a-1+1=a by omega]⟩

theorem shift_power (r a : ℕ) (ha : 2≤a) (x c : R) (i t u : ℕ) :
    ∃ z, c*(1+(r:R)^a*x)^(t+r^i*u)-c*(1+(r:R)^a*x)^t =
      (r:R)^(a+i)*((u:R)*c*x+r*z) := by
  obtain ⟨y,hy⟩ := one_unit r a (by omega) x t
  obtain ⟨z,hz⟩ := linear_step r a ha x i u
  refine ⟨c*(z+u*x*y+r*y*z),?_⟩
  rw [pow_add,hy,hz]
  ring
end

#print axioms shift_power
#print axioms linear_step
end ThreeCubesResearch.ICN
