import Dec29CycleLattice

/-! The exact norm divisibility required for the inverse transform at three. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable {n : ℤ} {B : Vec Eis}

theorem Regular.divides (h : Regular B) (j : 3∣n) : (27:Eis) ∣ N (n:Eis) B := by
  obtain ⟨k,rfl⟩ := j
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
  refine ⟨a^3+3*k*b^3-k^2*rho*c^3-3*k*a*b*rho*c,?_⟩
  rw [N,ha,hb,hc]
  push_cast
  linear_combination 9*(k:Eis)^2*rho*c^3*rho_sq

private theorem ram {a b c k q : Eis} (u : ¬rho∣k)
    (e : N (3*k) (⟨a,b,c⟩ : Vec Eis)=27*q) : Regular ⟨a,b,c⟩ := by
  let p := rho
  have h : Prime p := rho_prime
  have z : p^2 = -3 := rho_sq
  have r : a^3-k*p^2*b^3+k^2*p^4*c^3-k*p^4*a*b*c= -(p^6*q) := by
    rw [show p^4=9 by rw [show p^4=(p^2)^2 by ring,z];ring,
      show p^6= -27 by rw [show p^6=(p^2)^3 by ring,z];ring,z]
    simp only [N] at e
    linear_combination e
  have m : p∣a^3 :=
    ⟨k*p*b^3-k^2*p^3*c^3+k*p^3*a*b*c-p^5*q,by linear_combination r⟩
  obtain ⟨x,rfl⟩ := h.dvd_of_dvd_pow m
  have w : mixed p k x b c=p^3*(-p*q) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.ne_zero)
    unfold mixed
    linear_combination r
  obtain ⟨x₁,b₁,c₁,rfl,rfl,rfl,w₁⟩ := mixed_cancel h u w
  have m : p∣k*b₁^3 := by
    refine ⟨x₁^3+k^2*p*c₁^3-k*p^2*x₁*b₁*c₁+q,?_⟩
    unfold mixed at w₁
    linear_combination -w₁
  obtain ⟨y,rfl⟩ := h.dvd_of_dvd_pow ((h.dvd_or_dvd m).resolve_left u)
  exact ⟨⟨-x₁,by change p*(p*x₁)=_;linear_combination x₁*z⟩,
    ⟨-y,by change p*(p*y)=_;linear_combination y*z⟩,⟨c₁,rfl⟩⟩

theorem regular_of_norm (j : Ramified n) (h : (27:Eis) ∣ N (n:Eis) B) :
    Regular B := by
  obtain ⟨⟨k,rfl⟩,j⟩ := j
  obtain ⟨q,e⟩ := h
  obtain ⟨a,b,c⟩ := B
  push_cast at e
  exact ram (by rw [rho_int];omega) e

theorem real_of_norm (j : Ramified n) {U : Vec ℤ} (h : 27 ∣ N n U) :
    ∃ A, U=sc 3 A := by
  have c : N (n:Eis) (liftE U)=((N n U:ℤ):Eis) := by simp [N,liftE]
  have u : (27:Eis)∣N (n:Eis) (liftE U) := by
    rw [c]
    simpa using map_dvd (Int.castRingHom Eis) h
  obtain ⟨r,s,t⟩ := regular_of_norm j u
  rw [triple_iff] at r s
  rw [rho_dvd] at t
  simp [liftE] at r s t
  obtain ⟨a,ha⟩ := r
  obtain ⟨b,hb⟩ := s
  obtain ⟨c,hc⟩ := t
  exact ⟨⟨a,b,c⟩,Vec.ext ha hb hc⟩

#print axioms Regular.divides
#print axioms regular_of_norm
#print axioms real_of_norm

end ThreeCubesResearch.CycleGrid
