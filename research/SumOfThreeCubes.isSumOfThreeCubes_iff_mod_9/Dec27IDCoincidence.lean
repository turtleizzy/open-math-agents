import Mathlib

/-! Two points in distinct tangent planes in adapted coordinates.
The planes are Y=0 and X=0, and the line joining the two centers is Z=W=0. -/
namespace ThreeCubesResearch.ID.Coincidence

/-- Common divisibility of the six minors of (p,0,hu,hv), (0,q,kr,ks). -/
def Joint (g p q h k u v r s : ℤ) : Prop :=
  g ∣ p*q ∧ g ∣ p*(k*r) ∧ g ∣ p*(k*s) ∧
  g ∣ q*(h*u) ∧ g ∣ q*(h*v) ∧ g ∣ h*k*(u*s-v*r)

/-- A prescribed integer in the ideal of the coordinates. -/
def Scale (c p h u v : ℤ) : Prop :=
  ∃ a b e : ℤ, a*p+b*(h*u)+e*(h*v) = c

variable {g p q h k u v r s c d : ℤ}

theorem determinant (hj : Joint g p q h k u v r s)
    (hp : Scale c p h u v) (hq : Scale d q k r s) :
    g ∣ c*d*(u*s-v*r) := by
  obtain ⟨⟨i₀,h₀⟩,⟨i₁,h₁⟩,⟨i₂,h₂⟩,⟨i₃,h₃⟩,⟨i₄,h₄⟩,⟨i₅,h₅⟩⟩ := hj
  obtain ⟨a,b,e,rfl⟩ := hp
  obtain ⟨A,B,E,rfl⟩ := hq
  refine ⟨(a*A*i₀+a*B*i₁+a*E*i₂+b*A*i₃+e*A*i₄)*(u*s-v*r)
    +(b*u+e*v)*(B*r+E*s)*i₅,?_⟩
  linear_combination
    (u*s-v*r)*(a*A*h₀+a*B*h₁+a*E*h₂+b*A*h₃+e*A*h₄)+(b*u+e*v)*(B*r+E*s)*h₅

theorem primitive_iff (hp : Scale 1 p h u v) (hq : Scale 1 q k r s) :
    Joint g p q h k u v r s ↔ g ∣ p ∧ g ∣ q ∧ g ∣ u*s-v*r := by
  constructor
  · intro hj
    have hh := determinant hj hp hq
    obtain ⟨⟨i₀,h₀⟩,⟨i₁,h₁⟩,⟨i₂,h₂⟩,⟨i₃,h₃⟩,⟨i₄,h₄⟩,_⟩ := hj
    obtain ⟨a,b,e,ha⟩ := hp
    obtain ⟨A,B,E,hA⟩ := hq
    refine ⟨⟨A*i₀+B*i₁+E*i₂,?_⟩,⟨a*i₀+b*i₃+e*i₄,?_⟩,by simpa using hh⟩
    · linear_combination A*h₀+B*h₁+E*h₂-p*hA
    · linear_combination a*h₀+b*h₃+e*h₄-q*ha
  · rintro ⟨a,b,e⟩
    exact ⟨dvd_mul_of_dvd_left a _, dvd_mul_of_dvd_left a _, dvd_mul_of_dvd_left a _,
      dvd_mul_of_dvd_left b _, dvd_mul_of_dvd_left b _, dvd_mul_of_dvd_right e _⟩

theorem two_planes {U V : Fin 4 → ℤ} {x y a b : ℤ}
    (hp : a*U 0+x*V 0=p ∧ a*U 1+x*V 1=0 ∧ a*U 2+x*V 2=h*u ∧ a*U 3+x*V 3=h*v)
    (hq : b*U 0+y*V 0=0 ∧ b*U 1+y*V 1=q ∧ b*U 2+y*V 2=k*r ∧ b*U 3+y*V 3=k*s) :
    Joint (a*y-b*x) p q h k u v r s := by
  have hm (i j : Fin 4) : a*y-b*x ∣
      (a*U i+x*V i)*(b*U j+y*V j)-(a*U j+x*V j)*(b*U i+y*V i) :=
    ⟨U i*V j-U j*V i, by ring⟩
  obtain ⟨P₀,P₁,P₂,P₃⟩ := hp
  obtain ⟨Q₀,Q₁,Q₂,Q₃⟩ := hq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [P₀,P₁,Q₀,Q₁,mul_zero,sub_zero] using hm 0 1
  · simpa only [P₀,P₂,Q₀,Q₂,mul_zero,sub_zero] using hm 0 2
  · simpa only [P₀,P₃,Q₀,Q₃,mul_zero,sub_zero] using hm 0 3
  · simpa only [P₂,P₁,Q₂,Q₁,zero_mul,sub_zero,mul_comm q] using hm 2 1
  · simpa only [P₃,P₁,Q₃,Q₁,zero_mul,sub_zero,mul_comm q] using hm 3 1
  · have hh := hm 2 3
    rw [P₂,P₃,Q₂,Q₃] at hh
    convert hh using 1
    ring

#print axioms determinant
#print axioms primitive_iff
#print axioms two_planes

end ThreeCubesResearch.ID.Coincidence
