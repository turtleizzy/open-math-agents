import Dec27CRHessianRead

/-! A single weighted ratio criterion, valid also when three divides
    the content of the coefficient pair. -/
namespace ThreeCubesResearch.CRHessian

structure Scaled (n a v c r p q w g : ℤ) (h t u d : ℚ) : Prop where
  dn : d ≠ 0
  an : d*A h t u=a
  un : d*u=v
  cn : d*C n h t u=c
  rn : d*(1+j n h t u)=r
  pn : d*P h (C n h t u) (j n h t u)=3*p
  qn : d*Q h (C n h t u) (j n h t u)=3*q
  wn : d^2*W n h t u=(w:ℚ)^2
  ge : d^2*G h (C n h t u) (j n h t u)=g
  gn : g ≠ 0

structure Compatible (m l a v c r p q : ℤ) : Prop where
  content : ∃ b i j : ℤ, b≠0 ∧ i*c+j*r=b ∧ b∣m*v+p*l ∧ b∣m*a-q*l

variable {n m l k a v c r p q w g : ℤ} {h t u d : ℚ}

theorem Compatible.one (hc : IsCoprime c r) :
    Compatible m l a v c r p q := by
  obtain ⟨i,j,e⟩ := hc
  exact ⟨1,i,j,by decide,e,one_dvd _,one_dvd _⟩

theorem Compatible.three (hc : IsCoprime c r)
    (hp : 3 ∣ m*v+p*l) (hq : 3 ∣ m*a-q*l) :
    Compatible m l a v (3*c) (3*r) p q := by
  obtain ⟨i,j,e⟩ := hc
  exact ⟨3,i,j,by decide,by linear_combination 3*e,hp,hq⟩

theorem Compatible.solve (hc : Compatible m l a v c r p q)
    (eg : g=c*(3*q)+r*(3*p)) (ew : w^2=a*c-v*r)
    (eq : g*l=3*m*w^2) :
    ∃ y : ℤ, g*y=m*(a*(3*p)+v*(3*q)) := by
  obtain ⟨b,i,j,hb,ec,⟨x,ex⟩,⟨y,ey⟩⟩ := hc.content
  refine ⟨i*x+j*y,?_⟩
  apply mul_left_cancel₀ hb
  linear_combination -g*i*ex-g*j*ey+(i*p-j*q)*(eq+3*m*ew)+m*(i*v+j*a)*eg+
    m*(a*(3*p)+v*(3*q))*ec

theorem Scaled.det (f : Scaled n a v c r p q w g h t u d) :
    g=c*(3*q)+r*(3*p) ∧ w^2=a*c-v*r := by
  constructor
  · have eq : (g:ℚ)=(c:ℚ)*(3*q)+r*(3*p) := by
      rw [←f.ge,←f.cn,←f.qn,←f.rn,←f.pn]
      unfold G
      ring
    exact_mod_cast eq
  · have eq : (w:ℚ)^2=(a:ℚ)*c-v*r := by
      rw [←f.wn,←f.an,←f.cn,←f.un,←f.rn]
      unfold W
      ring
    exact_mod_cast eq

theorem Scaled.close (f : Scaled n a v c r p q w g h t u d)
    (en : n=k*m) (hk : k≠0) (sf : Squarefree (3*l))
    (hc : Compatible m l a v c r p q) (last : g*l=3*m*w^2) :
    ∃ x y : ℤ, x^3+(k*y)^3+(k*l-x)^3=n := by
  obtain ⟨eg,ew⟩ := f.det
  obtain ⟨y,ey⟩ := hc.solve eg ew last
  have gn : G h (C n h t u) (j n h t u) ≠ 0 := by
    apply right_ne_zero_of_mul (a:=d^2)
    rw [f.ge]
    exact_mod_cast f.gn
  have hw : W n h t u=(w/d)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero 2 f.dn),mul_comm]
    exact f.wn
  have ha : G h (C n h t u) (j n h t u)*((k*l:ℤ):ℚ)=3*n*(w/d)^2 := by
    rw [←hw]
    apply mul_left_cancel₀ (pow_ne_zero 2 f.dn)
    rw [←mul_assoc,f.ge,mul_left_comm (d^2),f.wn]
    exact_mod_cast (show g*(k*l)=3*n*w^2 by linear_combination k*last-3*w^2*en)
  have hv : d^2*V n h t u=(a:ℚ)*(3*p)+v*(3*q) := by
    rw [←f.an,←f.un,←f.pn,←f.qn]
    unfold V
    ring
  have hy : G h (C n h t u) (j n h t u)*((k*y:ℤ):ℚ)=n*V n h t u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 f.dn)
    rw [←mul_assoc,f.ge,mul_left_comm (d^2),hv]
    exact_mod_cast (show g*(k*y)=n*(a*(3*p)+v*(3*q)) by
      linear_combination k*ey-(a*(3*p)+v*(3*q))*en)
  have dv : k*l ∣ l*(n-(k*y)^3) := ⟨m-k^2*y^3,by linear_combination l*en⟩
  obtain ⟨x,hx⟩ := two h t u (w/d) hw gn ha hy
    (mul_ne_zero hk (right_ne_zero_of_mul sf.ne_zero)) sf dv
  exact ⟨x,y,hx⟩

#print axioms Compatible.one
#print axioms Compatible.three
#print axioms Compatible.solve
#print axioms Scaled.det
#print axioms Scaled.close

end ThreeCubesResearch.CRHessian
