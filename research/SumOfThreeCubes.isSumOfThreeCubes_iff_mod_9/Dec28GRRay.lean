import Dec28GRAffine

/-!
A finite test when two triples have a fixed common pair sum and
remaining coordinate. Scaling both triples also treats a prescribed
rational ratio of those data. The counting argument is separate.
-/

namespace ThreeCubesResearch.GRRay

variable {K J n x z X Z Y a d e p q y : ℤ}

def Common (K J n : ℤ) : Prop :=
  ∃ X Z x z Y : ℤ, X+Z=x+z ∧ J*(X^3+Z^3+Y^3)=K*n ∧ x^3+z^3+Y^3=n

structure Row (K J n a Y d e : ℤ) : Prop where
  source : J*(4*Y^3-a^3-3*a*d^2)=4*K*n
  target : 4*Y^3-a^3-3*a*e^2=4*n
  pd : 2∣d-a
  pe : 2∣e-a

def bound (K J n : ℤ) := |4*(K-J)*n|

theorem scale (hX : X^3+Z^3+Y^3=27*n) (hx : x^3+z^3+y^3=n)
    (hs : q*(X+Z)=p*(x+z)) (hY : q*Y=p*y) :
    Common (27*q^3) (p^3) (p^3*n) := by
  refine ⟨q*X,q*Z,p*x,p*z,p*y,by linear_combination hs,?_,?_⟩
  · rw [←hY]
    linear_combination p^3*q^3*hX
  · linear_combination p^3*hx

theorem aligned (hX : X^3+Z^3+Y^3=27*n) (hx : x^3+z^3+y^3=n)
    (hs : X+Z=3*(x+z)) (hY : Y=3*y) (ha : x+z≠0) :
    (X=3*x ∧ Z=3*z) ∨ (X=3*z ∧ Z=3*x) := by
  subst Y
  have h : 9*(x+z)*((X-3*x)*(X-3*z))=0 := by
    linear_combination hX-27*hx-(Z^2+Z*(3*(x+z)-X)+(3*(x+z)-X)^2)*hs
  have t := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by decide) ha)
  rcases mul_eq_zero.mp t with h|h <;> omega

theorem common_iff : Common K J n ↔ ∃ a Y d e : ℤ, Row K J n a Y d e := by
  constructor
  · rintro ⟨X,Z,x,z,Y,hs,hX,hx⟩
    refine ⟨-(x+z),Y,X-Z,x-z,?_,?_,by omega,by omega⟩
    · rw [←hs]
      linear_combination 4*hX
    · linear_combination 4*hx
  · rintro ⟨a,Y,d,e,h⟩
    obtain ⟨i,hi⟩ := h.pd
    obtain ⟨j,hj⟩ := h.pe
    have hd : d=a+2*i := by omega
    have he : e=a+2*j := by omega
    subst d e
    refine ⟨i,-a-i,j,-a-j,Y,by ring,?_,?_⟩
    · apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
      linear_combination h.source
    · apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
      linear_combination h.target

theorem Row.product (r : Row K J n a Y d e) :
    3*J*a*(e-d)*(e+d)=4*(K-J)*n := by
  linear_combination r.source-J*r.target

theorem Row.norm (r : Row K J n a Y d e) :
    (K-J)*(4*Y^3-a^3)=3*a*(K*e^2-J*d^2) := by
  linear_combination K*r.target-r.source

theorem Row.square (r : Row K J n a Y d e) :
    4*(K-J)^2*(4*Y^3-a^3)=3*a*(((K-J)*(e-d)+(K+J)*(e+d))^2-4*K*J*(e+d)^2) := by
  linear_combination 4*(K-J)*r.norm

theorem Row.div (r : Row K J n a Y d e) :
    a∣4*(K-J)*Y^3 := by
  exact ⟨(K-J)*a^2+3*(K*e^2-J*d^2),by linear_combination r.norm⟩

theorem Row.ne (r : Row K J n a Y d e) (h : K≠J) (hn : n≠0) :
    a≠0 ∧ e-d≠0 ∧ e+d≠0 ∧ 4*Y^3≠a^3 := by
  have hm : 3*J*a*(e-d)*(e+d)≠0 := by
    rw [r.product]
    exact mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr h)) hn
  simp only [ne_eq,mul_eq_zero,not_or] at hm
  have ha := hm.1.1.2
  refine ⟨ha,hm.1.2,hm.2,?_⟩
  intro he
  have h₁ : a^3+a^3+(-2*Y)^3=0 := by linear_combination -2*he
  have h₂ : (a:ℚ)^3+a^3+(-2*(Y:ℚ))^3=0 := by exact_mod_cast h₁
  have h₃ : (a:ℚ)≠0 := by exact_mod_cast ha
  rcases GRConic.cyclic h₂ with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩ <;> apply h₃ <;> linarith

private theorem dvd_bound {w M : ℤ} (hm : M≠0) (hw : w∣M) : |w|≤|M| := by
  obtain ⟨u,rfl⟩ := hw
  have hu : u ≠ 0 := fun t => hm (by rw [t,mul_zero])
  rw [abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (abs_pos.mpr hu)

theorem Row.sizes (r : Row K J n a Y d e) (h : K≠J) (hn : n≠0) :
    |a|≤bound K J n ∧ |d|≤bound K J n ∧ |e|≤bound K J n ∧ |Y|≤bound K J n := by
  have hm : 4*(K-J)*n≠0 := mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr h)) hn
  have ha : |a|≤bound K J n :=
    dvd_bound hm ⟨3*J*(e-d)*(e+d),by linear_combination -r.product⟩
  have hb : |e-d|≤bound K J n :=
    dvd_bound hm ⟨3*J*a*(e+d),by linear_combination -r.product⟩
  have hc : |e+d|≤bound K J n :=
    dvd_bound hm ⟨3*J*a*(e-d),by linear_combination -r.product⟩
  have hbd := abs_le.mp hb
  have hcd := abs_le.mp hc
  have he : |e|≤bound K J n := abs_le.mpr (by omega)
  have h₀ : |n|≤bound K J n := dvd_bound hm (dvd_mul_left _ _)
  refine ⟨ha,abs_le.mpr (by omega),he,?_⟩
  have h₁ : 4*|Y|^3≤4*|n|+|a|^3+3*|a| * |e|^2 := by
    calc
      4*|Y|^3 = |4*Y^3| := by rw [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<4)]
      _ = |4*n+a^3+3*a*e^2| := by congr 1;linear_combination r.target
      _ ≤ |4*n|+|a^3|+|3*a*e^2| := by
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = _ := by rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow];norm_num
  have h₂ := pow_le_pow_left₀ (abs_nonneg a) ha 3
  have h₃ := mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg e) he 2)
    (sq_nonneg _) ((abs_nonneg _).trans ha)
  by_contra! ho
  have h₄ := pow_le_pow_left₀ (by have := abs_nonneg n;omega : 0≤bound K J n+1)
    (show bound K J n+1≤|Y| by omega) 3
  nlinarith only [h₀,h₁,h₂,h₃,h₄,abs_nonneg n,sq_nonneg (bound K J n)]

theorem finite_iff (h : K≠J) (hn : n≠0) :
    Common K J n ↔ ∃ a Y d e : ℤ, |a|≤bound K J n ∧ |d|≤bound K J n ∧
      |e|≤bound K J n ∧ |Y|≤bound K J n ∧ Row K J n a Y d e := by
  rw [common_iff]
  constructor
  · rintro ⟨a,Y,d,e,r⟩
    obtain ⟨ha,hd,he,hy⟩ := r.sizes h hn
    exact ⟨a,Y,d,e,ha,hd,he,hy,r⟩
  · rintro ⟨a,Y,d,e,_,_,_,_,r⟩
    exact ⟨a,Y,d,e,r⟩

#print axioms scale
#print axioms aligned
#print axioms common_iff
#print axioms Row.product
#print axioms Row.norm
#print axioms Row.square
#print axioms Row.div
#print axioms Row.ne
#print axioms finite_iff

end ThreeCubesResearch.GRRay
