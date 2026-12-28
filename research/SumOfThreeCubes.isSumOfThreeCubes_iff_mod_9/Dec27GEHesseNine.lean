import Dec27GEHesseInverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Linarith

/-! A level divisible by nine but not by 27 is missed even
by the rational split source when all three output coordinates
are integral. -/

namespace ThreeCubesResearch.GESwitch

private theorem cube (z : ℤ) :
    (3∣z ∧ 27∣z^3) ∨ 9∣z^3-1 ∨ 9∣z^3+1 := by
  rcases (show 3∣z ∨ 3∣z-1 ∨ 3∣z+1 by omega) with h|h|h
  · exact Or.inl ⟨h,pow_dvd_pow_of_dvd h 3⟩
  · obtain ⟨u,hu⟩ := h
    right; left
    exact ⟨u+3*u^2+3*u^3,by rw [show z=1+3*u by omega]; ring⟩
  · obtain ⟨u,hu⟩ := h
    right; right
    exact ⟨u-3*u^2+3*u^3,by rw [show z= -1+3*u by omega]; ring⟩

private theorem split_nine {n x p d : ℤ} (hn : 9∣n)
    (h : 4*n=4*x^3+p^3-9*p*d^2) : 27∣n := by
  have d₉ : 9∣9*p*d^2 := ⟨p*d^2,by ring⟩
  rcases cube x with ⟨_,_⟩|h₁|h₁ <;> rcases cube p with ⟨hp,_⟩|h₂|h₂
  all_goals try omega
  have d₂₇ : 27∣9*p*d^2 := by
    obtain ⟨c,rfl⟩ := hp
    exact ⟨c*d^2,by ring⟩
  omega

private theorem row_nine {a b n x p : ℤ} (hn : 9∣n)
    (hb : ¬3∣b) (ha : 3∣a+2*b)
    (h : a*(p^3-2*x^3-n)=3*b*(n+x^3)) : 27∣n := by
  have ac := Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a by omega)
  have cc := Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a+b by omega)
  have ec := Int.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a+3*b by omega)
  have hp₃ : 3∣p^3+x^3 := by
    apply ac.dvd_of_dvd_mul_left
    obtain ⟨j,hj⟩ : 3∣n := by omega
    exact ⟨b*(n+x^3)+a*(x^3+j), by linear_combination h+a*hj⟩
  have hp₉ : 9∣p^3+x^3 := by
    rcases cube x with ⟨_,_⟩|hx|hx <;>
      rcases cube p with ⟨_,_⟩|hp|hp <;> omega
  have hx : 3∣x^3 := by
    apply cc.dvd_of_dvd_mul_left
    obtain ⟨j,hj⟩ := hp₉
    obtain ⟨k,hk⟩ := hn
    exact ⟨a*j-(a+3*b)*k, by
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      linear_combination -h+a*hj-(a+3*b)*hk⟩
  have xp : 27∣x^3 := pow_dvd_pow_of_dvd (Int.prime_three.dvd_of_dvd_pow hx) 3
  have pp : 27∣p^3 := pow_dvd_pow_of_dvd
    (Int.prime_three.dvd_of_dvd_pow (n:=3) (by omega : 3∣p^3)) 3
  apply (show IsCoprime 27 (a+3*b) from ec.pow_left (m:=3)).dvd_of_dvd_mul_left
  obtain ⟨j,hj⟩ := pp
  obtain ⟨k,hk⟩ := xp
  exact ⟨a*j-(2*a+3*b)*k,by linear_combination -h+a*hj-(2*a+3*b)*hk⟩


theorem rational_nine {n X L δ : ℤ} {x p d t : ℚ}
    (hn : 9∣n)
    (hs : 4*(n:ℚ)=4*x^3+p^3-9*p*d^2)
    (hr : t*(p^3-2*x^3-n)=3*((n:ℚ)+x^3))
    (hx : (X:ℚ)= -(1+t)*x)
    (hp : (L:ℚ)=t*p)
    (hd : (δ:ℚ)=(2+t)*d) :
    27∣n := by
  let a := t.num
  let b : ℤ := t.den
  have cp : IsCoprime a b := t.isCoprime_num_den
  have nb : b ≠ 0 := by unfold b; exact_mod_cast t.den_ne_zero
  have te : (a:ℚ)=t*b := by unfold a b; rw [Int.cast_natCast,Rat.mul_den_eq_num]
  have er : (a:ℚ)*(p^3-2*x^3-n)=3*b*((n:ℚ)+x^3) := by
    rw [te]
    linear_combination (b:ℚ)*hr
  have ex : (b:ℚ)*X= -(a+(b:ℚ))*x := by rw [te,hx];ring
  have ep : (b:ℚ)*L=a*p := by rw [te,hp];ring
  have ed : (b:ℚ)*δ=(a+2*(b:ℚ))*d := by rw [te,hd];ring
  have hx' := inverse_x nb cp er ex ep
  obtain ⟨y,hy⟩ := inverse_p cp hs hx' ep ed
  obtain ⟨z,rfl⟩ := hx'
  by_cases ha : 3∣a+2*b
  · have hb : ¬3∣b := by
      intro db
      have eb : 3∣a := by omega
      exact Int.prime_three.not_dvd_one (by
        obtain ⟨i,j,hij⟩ := cp
        rw [← hij]
        exact dvd_add (dvd_mul_of_dvd_right eb _) (dvd_mul_of_dvd_right db _))
    have he : a*(y^3-2*(2*z)^3-8*n)=3*b*(8*n+(2*z)^3) := by
      apply Int.cast_injective (α:=ℚ)
      push_cast
      rw [←hy]
      linear_combination 8*er
    have hz := row_nine (by omega : 9∣8*n) hb ha he
    omega
  · let A := a+2*b
    have hA : ¬3∣A := ha
    have he : 4*(8*n*A^3)=4*(2*z*A)^3+(y*A)^3-9*(y*A)*(2*b*δ)^2 := by
      apply Int.cast_injective (α:=ℚ)
      unfold A
      push_cast
      rw [←hy,show 2*(b:ℚ)*δ=2*((a:ℚ)+2*b)*d by linear_combination 2*ed]
      linear_combination 8*((a:ℚ)+2*b)^3*hs
    have dv : 9∣8*n*A^3 := dvd_mul_of_dvd_left (by omega) _
    have hz := split_nine dv he
    have ca : IsCoprime 27 (A^3) :=
      ((Int.prime_three.coprime_iff_not_dvd.mpr hA).pow_left (m:=3)).pow_right
    have hv := ca.dvd_of_dvd_mul_right hz
    omega

#print axioms rational_nine

end ThreeCubesResearch.GESwitch
