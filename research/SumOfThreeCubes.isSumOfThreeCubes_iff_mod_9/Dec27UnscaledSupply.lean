import Dec27UnscaledSelect

/-! Independent choice of the two leading coefficients in the exchange. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid Polynomial GUCone.Approx

noncomputable def obstacle (n m q c l G v j : ℤ) : ℤ[X] :=
  let t := C j*X + C v
  C G*C (n^2*P c l)*(B (C n) (C q) (C c) (C l) t*C m)*
    (B (C n) (C q) (C c) (C l) (-t)*C m)* C (n*h n q c l)

theorem eval_obstacle (n m q c l G v j t : ℤ) :
    (obstacle n m q c l G v j).eval t = avoid n m q c l G (j*t+v) := by
  simp only [obstacle,Polynomial.eval_mul,eval_add,eval_X,eval_C,eval_neg,eval_sub,eval_pow,
    B,N,side,h,L,rho,u,avoid,period,eval_ofNat,eval_one]

variable {n m d q c l G t₀ a b e f v : ℤ}

theorem force_ne (hm : 3∣m) {x : ℤ} (h : IsCoprime m x) : x ≠ 0 := by
  intro e
  have j := (coprime_factor h hm).isUnit_of_dvd (e ▸ dvd_zero _)
  norm_num [Int.isUnit_iff] at j

private theorem stays {g : ℤ[X]} (hg : g.eval 0≠0) {t : ℤ} (ht : 2*g.eval 0∣t) :
    g.eval t≠0 := by
  have e : 2*g.eval 0∣g.eval t-g.eval 0 :=
    (show 2*g.eval 0∣t-0 by simpa).trans (sub_dvd_eval_sub _ _ _)
  intro u
  rw [u,zero_sub,dvd_neg] at e
  obtain ⟨k,hk⟩ := e
  have j : (1:ℤ)=2*k := mul_left_cancel₀ hg (by linear_combination hk)
  omega

theorem Chart.supply (H : Chart n m d q c l G t₀ a b e f)
    (nm : m≠0) (hm : 3∣m) (hv : v ≡ t₀ [ZMOD G]) (av : avoid n m q c l G v≠0)
    (j w₁ w₂ : ℤ) :
    ∃ a₁ b₁ e₁ a₂ b₂ e₂ M : ℤ, M≠0 ∧ ∀ t : ℤ, M∣t →
      let z := j*t+v
      let x := bin n (path a₁ e₁ w₁ t) b₁
      let y := bin n (path a₂ e₂ w₂ t) b₂
      z ≡ t₀ [ZMOD G] ∧ Pair n m q c l G a b e f z x y := by
  let g := obstacle n m q c l G v j
  have eg (t : ℤ) : g.eval t=avoid n m q c l G (j*t+v) := eval_obstacle ..
  have ng : g.eval 0 ≠ 0 := by simpa [eg] using av
  obtain ⟨S,_,hS⟩ := H.good v hv
  obtain ⟨a₁,b₁,e₁,r,nr,fr⟩ := select nm ng hS.ux w₁
  let X₁ := poly n a₁ b₁ w₁ e₁
  have nx : X₁.eval 0≠0 := force_ne hm (coprime_mod (fr 0 (dvd_zero _)).1 hS.ux)
  have nk : (X₁*g).eval 0 ≠ 0 := by rw [Polynomial.eval_mul];exact mul_ne_zero nx ng
  obtain ⟨a₂,b₂,e₂,s,ns,fs⟩ := select nm nk hS.uy w₂
  refine ⟨a₁,b₁,e₁,a₂,b₂,e₂,G*(r*s)*(2*g.eval 0),
    mul_ne_zero (mul_ne_zero H.ng (mul_ne_zero nr ns)) (mul_ne_zero (by decide) ng),?_⟩
  intro t ht
  have ft := (dvd_mul_right _ _).trans ht
  have et := Int.modEq_zero_iff_dvd.mpr ((dvd_mul_right _ _).trans ft)
  have dt := (dvd_mul_left _ _).trans ft
  obtain ⟨hr,ur⟩ := fr t ((dvd_mul_right _ _).trans dt)
  obtain ⟨hs,us⟩ := fs t ((dvd_mul_left _ _).trans dt)
  unfold X₁ at us
  rw [Polynomial.eval_mul] at us
  simp only [eg,eval_poly] at hr ur hs us
  have nt := stays ng ((dvd_mul_left _ _).trans ht)
  rw [eg] at nt
  have c₁ := ur.of_mul_left_right
  have c₂ := us.of_mul_left_right.of_mul_left_right
  refine ⟨?_,nt,mul_ne_zero (force_ne hm (coprime_mod hr hS.ux))
    (force_ne hm (coprime_mod hs hS.uy)),c₁.symm.mul_left c₂.symm,⟨hr,hs⟩,?_⟩
  · refine Int.ModEq.trans ?_ hv
    simpa using (et.mul_left j).add_right v
  obtain ⟨z,hz⟩ := root_lin ur.of_mul_left_left.symm
  obtain ⟨w,hw⟩ := root_lin us.of_mul_left_left.symm
  refine ⟨_,_,nlin ..,nlin ..,hz.mulRoot hw ?_⟩
  rw [nlin,nlin]
  exact us.of_mul_left_right.of_mul_left_left

#print axioms Chart.supply
end ThreeCubesResearch.Unscaled
