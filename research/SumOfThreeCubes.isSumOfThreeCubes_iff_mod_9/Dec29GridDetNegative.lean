import Dec29GridDetDivisors

/-! The negative sign forces a zero rational parameter by primitive factorization. -/
namespace ThreeCubesResearch.GridDet

theorem primitive {a P Q : ℤ} (ha : a≠0) (hc : IsCoprime P Q) (hQ : Q≠0)
    (h : a^3*(2*P^3-9*P*Q^2+2*Q^3)=2*Q^3-9*P*Q^2) : P=0 := by
  let u := P-2*Q
  let v := 2*P^2+4*P*Q-Q^2
  have hd : u*v ∣ 2*P^3 := by
    refine ⟨1-a^3,?_⟩
    dsimp [u,v]
    linear_combination h
  have hu : u ∣ 16 := by
    have c : IsCoprime u Q := by
      obtain ⟨x,y,hxy⟩ := hc
      exact ⟨x,y+2*x,by dsimp [u]; linear_combination hxy⟩
    apply (c.pow_right (n:=3)).dvd_of_dvd_mul_right
    obtain ⟨k,hk⟩ := (dvd_mul_right u v).trans hd
    refine ⟨k-2*(P^2+2*P*Q+4*Q^2),?_⟩
    dsimp [u] at *
    linear_combination hk
  have hv : v ∣ 2 := by
    have c : IsCoprime v P := by
      obtain ⟨x,y,hxy⟩ := (hc.pow_right (n:=2))
      exact ⟨-y,x+y*(2*P+4*Q),by dsimp [v]; linear_combination hxy⟩
    exact (c.pow_right (n:=3)).dvd_of_dvd_mul_right ((dvd_mul_left v u).trans hd)
  rcases neg hQ hu hv (by dsimp [v,u]; ring) with he|he|he
  · dsimp [u] at he
    omega
  · have hp : P= -2*Q := by dsimp [u] at he; omega
    rw [hp] at h
    have ht : a^3=5 := by
      apply mul_left_cancel₀ (show 4*Q^3≠0 by exact mul_ne_zero (by decide) (pow_ne_zero 3 hQ))
      linear_combination h
    have ha1 : a<2 := by
      by_contra hh
      have e := le_of_not_gt hh
      have : (2:ℤ)^3≤a^3 := by gcongr
      omega
    have : a^3≤(1:ℤ)^3 := (show Odd 3 by decide).strictMono_pow.monotone (by omega)
    omega
  · dsimp [u] at he
    have he' : 2*Q-9*P=0 := by omega
    have hzero : 2*a^3*P^3=0 := by linear_combination h+(1-a^3)*Q^2*he'
    by_contra hp
    exact (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 3 ha)) (pow_ne_zero 3 hp)) hzero

theorem rational {a : ℤ} {t : ℚ} (ha : a≠0)
    (h : (a:ℚ)^3*(2*t^3-9*t+2)=2-9*t) : t=0 := by
  let P := t.num
  let Q : ℤ := t.den
  have hc : IsCoprime P Q := t.isCoprime_num_den
  have hQ : Q≠0 := by dsimp [Q]; exact_mod_cast t.den_ne_zero
  have he : (P:ℚ)=t*Q := by dsimp [P,Q]; push_cast; exact t.mul_den_eq_num.symm
  have eq : (a:ℚ)^3*(2*P^3-9*(P:ℚ)*Q^2+2*(Q:ℚ)^3)=2*(Q:ℚ)^3-9*(P:ℚ)*Q^2 := by
    rw [he]
    linear_combination (Q:ℚ)^3*h
  have hp := primitive ha hc hQ (by exact_mod_cast eq)
  rw [hp,Int.cast_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (by exact_mod_cast hQ)

#print axioms primitive
#print axioms rational

end ThreeCubesResearch.GridDet
