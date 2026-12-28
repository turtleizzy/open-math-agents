import Dec27IDJet
import Dec26GUNormIntegral

/-! Rational output from IDJet has integral summands once the sum and
third term are integral and the sum divides the two-cube cofactor. -/

namespace ThreeCubesResearch.IDJet

variable {n P y : ℤ}

theorem decode {q : ℚ} (hp : P∣n-y^3)
    (hq : (P:ℚ)*(P^2+3*q^2)=4*(n-(y:ℚ)^3)) :
    ∃ x z : ℤ, x+z=P ∧ x^3+y^3+z^3=n := by
  obtain ⟨U,hU⟩ := hp
  by_cases h : P=0
  · exact ⟨0,0, by omega, by rw [h] at hU;linear_combination -hU⟩
  have hp' : (P:ℚ)≠0 := by exact_mod_cast h
  have hU' : (n:ℚ)-(y:ℚ)^3=(P:ℚ)*U := by exact_mod_cast hU
  have e : 3*q^2=((4*U-P^2:ℤ):ℚ) := by
    apply mul_left_cancel₀ hp'
    push_cast
    linear_combination hq+4*hU'
  obtain ⟨r,hr⟩ := GUNorm.integral_square e
  rw [hr] at e
  have he : 3*r^2=4*U-P^2 := by exact_mod_cast e
  have hd : 2∣P+r := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=2)
    exact ⟨2*U+r*(P-r),by linear_combination he⟩
  obtain ⟨x,hx⟩ := hd
  refine ⟨x,P-x,by ring,?_⟩
  rw [show r=2*x-P by omega] at he
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination P*he-4*hU

theorem integral {B J H T D : ℚ} (hn : n≠0) (hd : D≠0)
    (hh : 18*(n:ℚ)^2*H=9*(n:ℚ)^2+8*(B^3*n+J^3)) (ht : T*J=(4*H-1)*n)
    (hD : D=den B J H T) (hp : (P:ℚ)*D=16*(B^3+n))
    (hy : (y:ℚ)= -B-H*P) (hdiv : P∣n-y^3) :
    ∃ x z : ℤ, x+z=P ∧ x^3+y^3+z^3=n := by
  apply decode (q:=diff B J H T n/(2*D)) hdiv
  apply square (Int.cast_ne_zero.mpr hn) hd hh ht hD hp hy
  field_simp

theorem divisor {B H j t M : ℤ} (hn : n*M≠0)
    (hh : 18*n^2*H=9*n^2+8*B^3*n+j^3) (ht : j*t=(4*H-1)*n)
    (hD : 4*M=4*(1-H)*B^2-4*B*t+3*t^2-(2*H+1)*j) (hp : P*M=B^3+n) :
    ∃ x z : ℤ, x+z=P ∧ x^3+(-B-H*P)^3+z^3=n := by
  have hn' : n≠0 := by intro e; simp [e] at hn
  have hm' : M≠0 := by intro e; simp [e] at hn
  have hm : (M:ℚ)≠0 := by exact_mod_cast hm'
  apply integral (B:=B) (J:=(j:ℚ)/2) (H:=H) (T:=2*t) (D:=16*M) hn' (by positivity)
  · have e : 18*(n:ℚ)^2*H=9*(n:ℚ)^2+8*(B:ℚ)^3*n+(j:ℚ)^3 := by exact_mod_cast hh
    linear_combination e
  · have e : (j:ℚ)*t=(4*(H:ℚ)-1)*n := by exact_mod_cast ht
    linear_combination e
  · have e : 4*(M:ℚ)=4*(1-(H:ℚ))*(B:ℚ)^2-4*(B:ℚ)*t+3*(t:ℚ)^2-(2*(H:ℚ)+1)*j :=
      by exact_mod_cast hD
    unfold den
    linear_combination 4*e
  · have e : (P:ℚ)*M=(B:ℚ)^3+n := by exact_mod_cast hp
    linear_combination 16*e
  · norm_cast
  · exact ⟨M+3*B^2*H+3*B*H^2*P+H^3*P^2,by linear_combination -hp⟩

#print axioms divisor
end ThreeCubesResearch.IDJet
