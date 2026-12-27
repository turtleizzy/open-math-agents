import Dec26GUFlexRotate

/-! Necessity of the coprime difference for primitive directions. -/
namespace ThreeCubesResearch.GUFlex

variable {b u t X Y C V L G H : ℤ}

theorem gap_cp {M : ℤ} (gap : X^2+X*Y+Y^2=b*M)
    (cp : IsCoprime X b) (ram : 3∣b → 3∣M) :
    IsCoprime (X-Y) b ∧ IsCoprime (2*X+Y) b ∧ IsCoprime 3 b := by
  have ct : IsCoprime 3 b := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    intro hb
    obtain ⟨k,hk⟩ := ram hb
    obtain ⟨r,hr⟩ := hb
    have h : 3∣(X-Y)^2 := by
      exact ⟨r*M-X*Y,by linear_combination gap+M*hr⟩
    obtain ⟨m,hm⟩ := Int.prime_three.dvd_of_dvd_pow h
    have h2 : 3∣X^2 := by
      refine ⟨r*k+m*X-m^2,?_⟩
      apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
      linear_combination gap+M*hr+3*r*hk+(2*X+Y-3*m)*hm
    exact Int.prime_three.not_isUnit (cp.isUnit_of_dvd'
      (Int.prime_three.dvd_of_dvd_pow h2) ⟨r,hr⟩)
  obtain ⟨a,c,h⟩ := (ct.mul_left (show IsCoprime (X^2) b from cp.pow_left))
  exact ⟨⟨a*(2*X+Y),c+a*M,by linear_combination h-a*gap⟩,
    ⟨a*(X-Y),c+a*M,by linear_combination h-a*gap⟩,ct⟩

theorem Cross.cp (r : Cross b X Y C H V G) :
    IsCoprime (X-Y) b ∧ IsCoprime (2*X+Y) b ∧ IsCoprime 3 b := by
  apply gap_cp (M:=b*(C-H)) (by linear_combination r.gap) r.reduced
  exact fun h => dvd_mul_of_dvd_left h _


theorem Rotate.cp (r : Rotate b u t X Y C V L G) (xy : IsCoprime X Y)
    (tu : IsCoprime t (b*u)) : IsCoprime (t*(X-Y)) (b*u) := by
  have e : X^2+X*Y+Y^2=b*u*(b*L) := by linear_combination r.gap
  have cp : IsCoprime X (b*u) := by
    have c : IsCoprime X (b*u*(b*L)) := by
      rw [←e,show X^2+X*Y+Y^2=Y^2+X*(X+Y) by ring]
      exact xy.pow_right.add_mul_left_right _
    exact c.of_mul_right_left
  apply tu.mul_left
  suffices 3∣b*u → 3∣b*L from (gap_cp e cp this).1
  intro dv
  have cx : IsCoprime 3 X := (cp.of_isCoprime_of_dvd_right dv).symm
  have ct : IsCoprime 3 t := (tu.of_isCoprime_of_dvd_right dv).symm
  obtain ⟨a,ha⟩ := dv
  have h : 3∣(X-Y)^2 := by exact ⟨a*(b*L)-X*Y,by linear_combination e+(b*L)*ha⟩
  obtain ⟨m,hm⟩ := Int.prime_three.dvd_of_dvd_pow h
  apply dvd_mul_of_dvd_right
  apply (cx.mul_right ct).dvd_of_dvd_mul_right
  exact ⟨X*t*L-m*t*L-C*(X-m)-a*G,by
    linear_combination -r.second+(-t*L+C)*hm-G*ha⟩

theorem primitive_rotate_iff (nb : b≠0) (nu : u≠0)
    (cubic : t*(X^3-Y^3)+3*u*C*Y*b^2=u^2*V*b^3)
    (xy : IsCoprime X Y) (tu : IsCoprime t (b*u)) :
    (∃ L G : ℤ, Rotate b u t X Y C V L G) ↔ IsCoprime (t*(X-Y)) (b*u) := by
  exact ⟨fun ⟨_,_,r⟩ => r.cp xy tu,fun cp => rotate nb nu cp cubic⟩

#print axioms Cross.cp
#print axioms primitive_rotate_iff

end ThreeCubesResearch.GUFlex
