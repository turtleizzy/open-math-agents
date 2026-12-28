import Dec27CRChordLimit

/-! If V is integral as well as the target, the entire first pair sum
divides an integer depending only on the level. -/
namespace ThreeCubesResearch.CubicReturn.Chord

def FromInt (u : ℚ) (x y z : ℤ) : Prop :=
  ∃ A B C : ℤ, ∃ m : ℚ, m=u^2*((A:ℚ)+B)+C ∧ m=u*((A:ℚ)^2-(B:ℚ)^2)+(C:ℚ)^2 ∧
    (x:ℚ)=A+(1-3*m)*u ∧ (y:ℚ)=B-(1-3*m)*u ∧ (z:ℚ)=C+(1-3*m)

variable {x y z n l a b : ℤ}

theorem FromInt.rational {u : ℚ} (h : FromInt u x y z) : From u x y z := by
  obtain ⟨A,B,C,m,r⟩ := h
  exact ⟨A,B,C,m,r⟩

theorem integer_condition (hb : b ≠ 0) (cp : IsCoprime a b)
    (hs : x+y=l*b^2) (h : FromInt ((a:ℚ)/b) x y z) :
    2*b∣3*l*a^2+3*z-1 := by
  obtain ⟨A,B,C,m,hv,_,hx,hy,hz⟩ := h
  let u : ℚ := (a:ℚ)/b
  have k : (b:ℚ)≠0 := by exact_mod_cast hb
  have hk : u*b=a := by unfold u; field_simp
  have hq : ((z-C:ℤ):ℚ)*a=(((x-A:ℤ)*b:ℤ):ℚ) := by
    push_cast
    change (x:ℚ)=A+(1-3*m)*u at hx
    linear_combination (a:ℚ)*hz - (b:ℚ)*hx - (1-3*m)*hk
  have hbz : b∣z-C := by
    apply cp.symm.dvd_of_dvd_mul_right
    rw [show (z-C)*a=(x-A)*b by exact_mod_cast hq]
    exact dvd_mul_left b _
  obtain ⟨t,ht⟩ := hbz
  refine ⟨t,?_⟩
  have e : (A:ℚ)+B=(l:ℚ)*b^2 := by
    have r : (x:ℚ)+y=(l:ℚ)*b^2 := by exact_mod_cast hs
    linear_combination r-hx-hy
  have r : m=(l:ℚ)*a^2+C := by
    change m=u^2*((A:ℚ)+B)+C at hv
    rw [hv,e]
    linear_combination (l:ℚ)*(u*b+a)*hk
  have eq : 3*(l:ℚ)*a^2+3*z-1=2*(b:ℚ)*t := by
    have g : (z:ℚ)-C=(b:ℚ)*t := by exact_mod_cast ht
    linear_combination 2*g+hz-3*r
  exact_mod_cast eq

theorem integral_limit {u : ℚ} (hn : n=x^3+y^3+z^3) (h : FromInt u x y z) :
    x+y∣(n^2-1)*(27*n^2-1)^2 := by
  have hb : (u.den:ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have cp := u.isCoprime_num_den
  have hi : FromInt ((u.num:ℚ)/(u.den:ℤ)) x y z := by
    rw [Int.cast_natCast,Rat.num_div_den]
    exact h
  obtain ⟨l,hl,_,d,e⟩ := rational_limit hb cp hn ((fraction hb x y z).mp hi.rational)
  rw [hl]
  exact mul_dvd_mul d (pow_dvd_pow_of_dvd (e (integer_condition hb cp hl hi)) _)

#print axioms FromInt.rational
#print axioms integer_condition
#print axioms integral_limit

end ThreeCubesResearch.CubicReturn.Chord
