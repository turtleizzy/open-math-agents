import Dec27IDGeneralAxis

/-! Every denominator prime selects one coordinate. The corresponding
cube residue lifts to the square of that denominator part. -/
namespace ThreeCubesResearch.ID.Translate

variable {n G D a b c u v w d e t : ℤ}

theorem Jet.ground_cube (j : Jet n G D a b c u v w)
    (h : Reduced D a b c) (hd : e∣D) (ha : e∣a) : e^2∣G-u^3 := by
  have hc : IsCoprime (e^2) b := (j.unit_pair h hd ha).of_mul_right_left.pow_left
  have h₁ : e^3∣b^3+c^3 := by
    rw [show b^3+c^3=D^3*n-a^3 by linear_combination j.source]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) n) (pow_dvd_pow_of_dvd ha _)
  have h₂ : e^2∣v*b^2+w*c^2 := by
    rw [show v*b^2+w*c^2=3*D^2*G-u*a^2 by linear_combination j.second]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd _) 3) G)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ha _) u)
  rw [show G-u^3=v^3+w^3 by linear_combination -j.base]
  exact square_factor ((pow_dvd_pow e (by decide : 2≤3)).trans h₁) h₂ hc

theorem cube_residue (h₀ : n*(1-d)=27*G) (hd : e∣d) (h₁ : e^2∣G-u^3)
    {x : ℤ} (h₂ : e^2∣x-(3+d)*u) : e^2∣n-x^3 := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨c,hc⟩ := h₂
  let U := (3+d)*u
  have hx : x^3-U^3=e^2*(c*(x^2+x*U+U^2)) := by
    change x-U=e^2*c at hc
    linear_combination (x^2+x*U+U^2)*hc
  have hr : n-U^3=e^2*(a^2*(n-(9+d)*u^3)+27*(1+d)*b) := by
    unfold U
    linear_combination (1+d)*h₀ + 27*(1+d)*hb +
      (n-(9+d)*u^3)*(d+e*a)*ha
  exact ⟨a^2*(n-(9+d)*u^3)+27*(1+d)*b-c*(x^2+x*U+U^2),
    by linear_combination hr-hx⟩

structure Part (n G D a b c u e t : ℤ) : Prop where
  divisor : e∣D
  divides : e∣a
  others : IsCoprime e (b*c)
  center : e^2∣a-D*u
  base : e^2∣G-u^3
  output : e^2∣n-(3*u+t*a)^3

theorem Jet.part (j : Jet n G D a b c u v w) (hn : n≠0)
    (h : Reduced D a b c) (h₀ : n*(1-D*t)=27*G) (hd : e∣D) (ha : e∣a) :
    Part n G D a b c u e t := by
  have h₁ := j.center hn h h₀ (dvd_mul_right ..) hd ha
  have h₂ := j.ground_cube h hd ha
  refine ⟨hd,ha,j.unit_pair h hd ha,h₁,h₂,?_⟩
  apply cube_residue h₀ (dvd_mul_of_dvd_left hd t) h₂
  rw [show 3*u+t*a-(3+D*t)*u=t*(a-D*u) by ring]
  exact dvd_mul_of_dvd_right h₁ t

theorem Jet.split (j : Jet n G D a b c u v w) (hn : n≠0)
    (h : Reduced D a b c) (h₀ : n*(1-D*t)=27*G) :
    ∃ e f g : ℤ, D=e*f*g ∧ Part n G D a b c u e t ∧
      Part n G D b c a v f t ∧ Part n G D c a b w g t := by
  obtain ⟨k,g,hk,hg,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (j.support hn h₀ (dvd_mul_right ..))
  obtain ⟨e,f,he,hf,eq'⟩ := exists_dvd_and_dvd_of_dvd_mul hk
  rw [eq'] at eq
  exact ⟨e,f,g,eq,j.part hn h h₀ ⟨f*g,by rw [eq,mul_assoc]⟩ he,
    j.cycle.part hn h.cycle h₀ ⟨e*g,by rw [eq];ring⟩ hf,
    j.cycle.cycle.part hn h.cycle.cycle h₀ ⟨e*f,by rw [eq];ring⟩ hg⟩

#print axioms Jet.ground_cube
#print axioms cube_residue
#print axioms Jet.part
#print axioms Jet.split

end ThreeCubesResearch.ID.Translate
