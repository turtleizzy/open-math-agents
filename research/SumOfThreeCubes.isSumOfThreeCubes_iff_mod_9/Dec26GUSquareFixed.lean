import Dec26GUSquareOrbit

/-! Two constraints at fixed level. The sign split prescribes cubic
residues modulo both factors. The auxiliary modulus has an explicit
lower bound when s is positive and 4n<s³. -/
namespace ThreeCubesResearch.GUSquare

variable {f g p q u j l a b s n v w H : ℤ}

theorem signs {x d : ℤ} (eq : f*g=3*s) (he : 4*n=s^3+4*x^3+3*s*d^2)
    (hf : f∣1+2*u*x) :
    f∣3*(8*u^3*n+1) := by
  obtain ⟨r,hr⟩ := hf
  have h₁ : f∣1+(2*u*x)^3 := by
    exact ⟨r*(1-2*u*x+(2*u*x)^2),by linear_combination (1-2*u*x+(2*u*x)^2)*hr⟩
  have h₂ : f∣24*u^3*(n-x^3) := by
    exact ⟨2*u^3*g*(s^2+3*d^2),by
      linear_combination 6*u^3*he-2*u^3*(s^2+3*d^2)*eq⟩
  rw [show 3*(8*u^3*n+1)=3*(1+(2*u*x)^3)+24*u^3*(n-x^3) by ring]
  exact dvd_add (dvd_mul_of_dvd_right h₁ (3:ℤ)) h₂

theorem Split.fixed (h : Split f g p q u j l a b) (eq : f*g=3*s)
    (ne : s*(p*q)≠0)
    (hn : 64*u^6*(4*n-s^3)=3*s*((j*l)^2+6*(p*q)*(j*l)-3*(p*q)^2)+
      4*(f^2*p^3*j-g^2*q^3*l)) :
    f∣3*(8*u^3*n+1) ∧ g∣3*(8*u^3*n-1) := by
  obtain ⟨d,v,e,hp,_,ht,_⟩ := h.chart eq
  have nz := h.nz
  have c := mul_left_cancel₀ (show 64*u^6≠0 by positivity)
    (hn.trans (h.level eq ne hp ht).symm)
  have he : 4*n=s^3+4*(a*b)^3+3*s*d^2 := by linear_combination c
  constructor
  · exact signs eq he ⟨2*p^2*a*(a*b)+g*(p*q)*d,by
      linear_combination -e-(p*q)*d*eq⟩
  have hf : g∣1+2*(-u)*(a*b) := by
    exact ⟨-2*q^2*b*(a*b)+f*(p*q)*d,by
      linear_combination -e-(p*q)*d*eq+2*(a*b)*h.sum⟩
  rw [show 3*(8*u^3*n-1)= -(3*(8*(-u)^3*n+1)) by ring]
  exact dvd_neg.mpr (signs ((mul_comm g f).trans eq) he hf)

theorem fixed (h : value s (4*n-s^3) u v w=1) :
    s∣64*n^2*u^6-1 := by
  rw [quadratic] at h
  exact ⟨4*u^6*s^2*(8*n-s^3)-B u v w*(4*n-s^3)-C u v w*s,by linear_combination h⟩

theorem growth (h : value s (-H) u v w=1) (hs : 0<s) (hh : 0<H) :
    u^6*H+u^2<3*s*w^2 := by
  have hu : u≠0 := by
    intro e
    rw [e,quadratic] at h
    unfold B C at h
    have c : (3:ℤ)∣1 :=
      ⟨-w^2*s*H+12*v^3*w*s^2,by linear_combination -h⟩
    norm_num at c
  let x := -P s (-H) u v
  let t := -T s (-H) u v w
  have hx : x=H*u^2+3*s*v^2 := by unfold x P;ring
  have hu1 : 1≤u^2 := by nlinarith [sq_nonneg (u+1),sq_nonneg (u-1),sq_pos_of_ne_zero hu]
  have hq : u^2≤x := by rw [hx];nlinarith [mul_nonneg hs.le (sq_nonneg v)]
  have xp : 0<x := by omega
  have e : t^2=u^2+3*s*x*w^2 := by
    have e := square s (-H) u v w
    rw [h] at e
    unfold x t
    linear_combination e
  have r : 4*u^2*x^2-4*t*x+1= -(3*s*w^2*H) := by
    unfold x t T
    unfold value at h
    linear_combination -h
  have rw : 0≤3*s*w^2*H := by positivity
  have th : u^2*x<t := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_right he xp.le]
  have sq : (u^2*x+1)^2≤t^2 := by
    exact pow_le_pow_left₀ (by positivity) (show u^2*x+1≤t by omega) 2
  have g : u^4*x+u^2<3*s*w^2 := by
    apply lt_of_mul_lt_mul_right _ xp.le
    nlinarith [show u^2≤u^2*x from le_mul_of_one_le_right (sq_nonneg u) (by omega)]
  apply lt_of_le_of_lt _ g
  rw [hx]
  nlinarith [show 0≤3*s*v^2*u^4 by positivity]

#print axioms Split.fixed
#print axioms growth
end ThreeCubesResearch.GUSquare
