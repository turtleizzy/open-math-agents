import Dec28EBData

namespace ThreeCubesResearch.QuadraticContact

variable {p t u σ : ℚ}

def low (p t u : ℚ) := (-p*t^2+p^2*u)^3+(-p^2*t^2-u)^3

set_option maxHeartbeats 600000 in
theorem moments {T : ℚ} (pn : p ≠ 0)
    (hu : t^2*T=p*u) (hs : 3*p*σ=t*(6*T+(p^3-1))) (h : Param p t u σ) :
    p^3*low p t u=t^6*(p^3+1)*V (p^3) (p^3-1) T ∧
    p^2*low p t u=t^5*(p^3+1)*U (p^3) (p^3-1) T ∧
    3*p*low p t u=t^4*(p^3+1)*W (p^3-1) T := by
  have uu : u=t^2*T/p := (eq_div_iff pn).mpr (by linear_combination -hu)
  have ss : σ=t*(6*T+(p^3-1))/(3*p) :=
    (eq_div_iff (mul_ne_zero (by norm_num) pn)).mpr (by linear_combination hs)
  have j := h.one
  have k := h.two
  unfold low U V W
  refine ⟨?_,?_,?_⟩
  · rw [uu]
    field_simp [pn]
    ring
  · rw [←j,uu,ss]
    field_simp [pn]
    ring
  rw [←k,uu,ss]
  field_simp [pn]
  ring

theorem Param.relation (h : Param p t u σ) (pn : p≠0) (np : p^3+1≠0) (nt : t≠0)
    (nl : low p t u≠0) :
    let T := off p t u
    F (p^3) (p^3-1) T=0 ∧ U (p^3) (p^3-1) T≠0 ∧
      t*V (p^3) (p^3-1) T=p*U (p^3) (p^3-1) T ∧
      p^3*low p t u=t^6*(p^3+1)*V (p^3) (p^3-1) T := by
  let T := off p t u
  obtain ⟨ev,eu,ew⟩ := moments pn (from_off p t u nt) (h.sigma np nt) h
  have g : t*V (p^3) (p^3-1) T=p*U (p^3) (p^3-1) T := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 nt) np)
    linear_combination p*eu-ev
  have j : p*W (p^3-1) T=3*t*U (p^3) (p^3-1) T := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 nt) np)
    linear_combination 3*eu-p*ew
  refine ⟨?_,?_,g,ev⟩
  · rw [←identity]
    apply mul_left_cancel₀ pn
    linear_combination -(V (p^3) (p^3-1) T)*j - (3*U (p^3) (p^3-1) T)*g
  intro k
  exact mul_ne_zero (pow_ne_zero 2 pn) nl (by rw [eu,k,mul_zero])

#print axioms Param.relation

end ThreeCubesResearch.QuadraticContact
