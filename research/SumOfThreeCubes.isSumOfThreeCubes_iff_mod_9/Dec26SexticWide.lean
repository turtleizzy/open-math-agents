import Dec26SexticOpen

/-! The same image when one of g+h/2 and g-h/2 vanishes.
In fact the auxiliary equation survives before imposing the cube condition. -/

namespace ThreeCubesResearch.SexticCubic

open SexticPair

variable {n s z r u a g h k w : ℚ}

theorem two_polar (n u a g h : ℚ) :
    (u^2/2-a/3)^3+Z n u a g h*(u^2/2-a/3)+n*((g+h/2)*u)^3=D n u a g h/3 ∧
    (u^2/2+a/3)^3+Z n u a g h*(u^2/2+a/3)+n*((g-h/2)*u)^3= -D n u a g h/3 := by
  unfold Z D K
  constructor <;> ring

theorem aux_of_polar {v l : ℚ} (nv : v≠0) (hs : s= -k*w^2)
    (he : l^3+k*z*l+n*v^3=k^2*w*r/3) : Aux n s z r := by
  refine ⟨l/v,k*w/v,?_⟩
  rw [hs]
  field_simp
  linear_combination -3*k*w^2*he

theorem approximate_aux (hu : u≠0) (hk : k≠0) (hc : coeff n u a g h=k)
    (hs : s= -k*w^2) (hz : Z n u a g h=k*z) (hr : D n u a g h=k^2*w*r) :
    Aux n s z r := by
  obtain ⟨h₁,h₂⟩ := two_polar n u a g h
  rw [hz,hr] at h₁ h₂
  by_cases np : g+h/2=0
  · have nq : g-h/2≠0 := by
      intro eq
      have ng : g=0 := by linear_combination np/2+eq/2
      have nh : h=0 := by linear_combination np-eq
      apply hk
      rw [←hc,ng,nh]
      simp [coeff,K]
    have b := aux_of_polar (n:=n) (z:=z) (r:=-r) (l:=u^2/2+a/3)
      (mul_ne_zero nq hu) hs (by linear_combination h₂)
    simpa using aux_swap b
  · exact aux_of_polar (mul_ne_zero np hu) hs h₁

def Wide (n s z r : ℚ) : Prop :=
  ∃ u a g h k w : ℚ, u≠0 ∧ k≠0 ∧ w≠0 ∧
    coeff n u a g h=k ∧ S n u a g h=(k*w)^3 ∧
    s= -k*w^2 ∧ Z n u a g h=k*z ∧ D n u a g h=k^2*w*r

theorem wide_iff (hn : ∀ t : ℚ, n≠t^3) (hs : s≠0) (hne : 2*s^3+9*n≠0) :
    Wide n s z r ↔ 4*z^3-3*s*r^2=s^3+4*n ∧ Aux n s z r := by
  constructor
  · rintro ⟨u,a,g,h,k,w,hu,hk,hw,hc,he,hS,hz,hr⟩
    refine ⟨?_,approximate_aux hu hk hc hS hz hr⟩
    have id := SexticPair.identity n u a g h
    rw [hc,he,hz,hr] at id
    rw [hS]
    apply mul_left_cancel₀ (pow_ne_zero 3 hk)
    linear_combination id
  · intro he
    obtain ⟨u,a,p,q,k,w,hu,_,hk,hw,hc,hS,hs',hz,hr⟩ :=
      (free_iff hn hs hne).mpr he
    exact ⟨u,a,_,_,k,w,hu,hk,hw,hc,hS,hs',hz,hr⟩

theorem zero_u (hk : k≠0) (hw : w≠0)
    (hc : coeff n 0 a g h=k) (he : S n 0 a g h=(k*w)^3) :
    ∃ t : ℚ, n=2*t^3 := by
  have h₁ : k=n*K g h^2 := by unfold coeff at hc; linear_combination -hc
  have nn : n≠0 := by intro h; apply hk; rw [h₁,h]; ring
  have nK : K g h≠0 := by intro h; apply hk; rw [h₁,h]; ring
  rw [h₁] at he
  unfold S at he
  refine ⟨-1/(K g h*w),?_⟩
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nn) (pow_ne_zero 3 nK))
  linear_combination -he

#print axioms approximate_aux
#print axioms wide_iff
#print axioms zero_u

end ThreeCubesResearch.SexticCubic
