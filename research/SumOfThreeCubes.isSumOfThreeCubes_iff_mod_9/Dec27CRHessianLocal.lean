import Dec27CRHessianPrime

/-! A fixed integer chart and prime multipliers at every precision.
   Only the last scalar congruence needs to become equality. -/
namespace ThreeCubesResearch.CRHessian

structure Frame (m h t u c k w g : ℤ) : Prop where
  ceq : C (3*m) h t u=c
  keq : j (3*m) h t u=k
  weq : W (3*m) h t u=(w:ℚ)^2
  geq : G h c k=g
  pair : ∃ p q : ℤ, P h c k=3*p ∧ Q h c k=3*q
  cp : IsCoprime c (1+k)
  wn : w ≠ 0
  gn : g ≠ 0

variable {m h t u c k w g l : ℤ}

theorem Frame.close (e : Frame m h t u c k w g) (mn : m≠0)
    (sf : Squarefree (3*l)) (last : g*l=9*w^2) :
    ∃ x y : ℤ, x^3+(m*y)^3+(m*l-x)^3=3*m := by
  obtain ⟨p,q,hp,hq⟩ := e.pair
  let b := t^2+h*u
  have hb : A h t u=b := by unfold A b; push_cast; rfl
  have eg : g=c*(3*q)+(1+k)*(3*p) := by
    have eq := e.geq.symm
    unfold G at eq
    rw [hp,hq] at eq
    exact_mod_cast eq
  have ew : (b:ℚ)*c-u*(1+k)=(w:ℚ)^2 := by
    have eq := e.weq
    unfold W at eq
    rw [hb,e.ceq,e.keq] at eq
    exact eq
  have el : (g:ℚ)*l=3*(3:ℤ)*w^2 := by
    norm_num
    exact_mod_cast last
  obtain ⟨y,ey⟩ := integral_second ew eg el e.cp
  have hY : G h (C ((3*m:ℤ):ℚ) h t u) (j ((3*m:ℤ):ℚ) h t u)*(m*y:ℤ)=
      ((3*m:ℤ):ℚ)*V ((3*m:ℤ):ℚ) h t u := by
    unfold V
    push_cast
    rw [e.ceq,e.keq,e.geq,hb,hp,hq]
    have yq : (g:ℚ)*y=3*((b:ℚ)*(3*p)+u*(3*q)) := by exact_mod_cast ey
    linear_combination m*yq
  have hA : G h (C ((3*m:ℤ):ℚ) h t u) (j ((3*m:ℤ):ℚ) h t u)*(m*l:ℤ)=
      3*((3*m:ℤ):ℚ)*w^2 := by
    push_cast
    rw [e.ceq,e.keq,e.geq]
    push_cast at el
    linear_combination m*el
  have dv : m*l ∣ l*(3*m-(m*y)^3) := ⟨3-m^2*y^3,by ring⟩
  obtain ⟨x,hx⟩ := two h t u w (by push_cast;exact e.weq) (by
    push_cast
    rw [e.ceq,e.keq,e.geq]
    exact_mod_cast e.gn) hA hY (mul_ne_zero mn (right_ne_zero_of_mul sf.ne_zero)) sf dv
  exact ⟨x,y,hx⟩

open Chart in
theorem tower (m : ℤ) (N : ℕ) (hn : 0<N) :
    ∃ h t u c₀ k₀ w₀ g₀ : ℤ, Frame m h t u c₀ k₀ w₀ g₀ ∧
      ∀ P i : ℕ, ∃ l : ℕ, P<l ∧ l.Prime ∧
        g₀*l ≡ 9*w₀^2 [ZMOD (N:ℤ)^i] := by
  obtain ⟨b,r,e⟩ := Chart.sample m N
  obtain ⟨nw,ng,pr⟩ := e.primes hn
  let f := m*b^3
  refine ⟨H r,T m b r,U b r,Chart.c f r,Chart.k f r,b*Chart.w f r,Chart.g f r,
    ⟨c_eq m b r,k_eq m b r,w_eq m b r,?_,?_,cop e.div,?_,ng⟩,pr⟩
  · have he := g_eq m b r
    rw [c_eq,k_eq] at he
    exact he
  · obtain ⟨⟨p,hp⟩,⟨q,hq⟩,_⟩ := e.good
    refine ⟨p,q,?_,?_⟩
    · unfold P H f
      unfold Chart.p at hp
      push_cast
      have eq := congrArg (fun a : ℤ => (a:ℚ)) hp
      push_cast at eq
      exact eq
    · unfold Q H f
      unfold Chart.q at hq
      push_cast
      have eq := congrArg (fun a : ℤ => (a:ℚ)) hq
      push_cast at eq
      exact eq
  exact mul_ne_zero (fun h => e.nz (h.symm ▸ dvd_zero 3)) nw

#print axioms Frame.close
#print axioms tower
end ThreeCubesResearch.CRHessian
