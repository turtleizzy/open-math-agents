import Dec30QCIncClear
import Dec30SecFiber

/-! Input clearing and the equal-pair exception on the integer secant. -/
namespace ThreeCubesResearch.QC

namespace Center

open GURotateSecant

structure Hit (n x y u : ℤ) (p q h : ℚ) : Prop where
  output : x^3+y^3+u^3=n
  level : q^3=V (n:ℚ) p h
  weight : W (n:ℚ) p h*(x+y)=3*p*n*(n+q^3)
  third : q^2*u=n-B p h*(x+y)
  difference : 3*q^3*(x-y)=Q (n:ℚ) p h*(x+y)+P (n:ℚ) p h

theorem image_iff {n x y u : ℤ} {q : ℚ} (he : x^3+y^3+u^3=n) :
    SecantMap.ImageAt n (x+y) (x-y) u q ↔ ∃ p h : ℚ, Hit n x y u p q h := by
  constructor
  · rintro ⟨p,h,a,b,c,d⟩
    exact ⟨p,h,he,a,b,c,d⟩
  rintro ⟨p,h,_,a,b,c,d⟩
  exact ⟨p,h,a,b,c,d⟩

theorem noncube {n : ℤ} (hn : Hard n) (a : ℤ) : a^3 ≠ n := by
  intro h
  exact pair_nonzero (s:=0) (y:=0) (u:=a) hn (by rw [← h];ring) (dvd_zero _)

variable {n p q x y u : ℤ} {h : ℚ}

theorem clear_hit (hn : Hard n) (hi : Hit n x y u p q h) :
    ∃ a : ℤ, h=a ∧ Inc n p q a (x+y) y u ∧ W n p a*(x+y)=3*p*n*(n+q^3) := by
  have ho : n=(x+y)*((x+y)^2-3*(x+y)*y+3*y^2)+u^3 := by
    linear_combination -hi.output
  have he : (q:ℚ)^3=n+p*(2*(p:ℚ)^2+3*h) := by
    have he := hi.level
    unfold V at he
    linear_combination he
  have ht : (q:ℚ)^2*u=n-((p:ℚ)^2+h)*↑(x+y) := by
    rw [Int.cast_add]
    exact hi.third
  have hy : 3*(q:ℚ)^3*y=p*(3*(p:ℚ)^2+4*h)*↑(x+y)-3*(p:ℚ)*n+h*(2*(p:ℚ)^2+3*h) := by
    have hd := hi.difference
    unfold Q P at hd
    rw [Int.cast_add]
    linear_combination (3*((x:ℚ)+y)*he-hd)/2
  obtain ⟨a,rfl⟩ := integer_shift (pair_nonzero hn ho) he ht hy
  have hw := hi.weight
  unfold W at hw
  refine ⟨a,rfl,⟨by exact_mod_cast he,by exact_mod_cast ht,by exact_mod_cast hy,ho⟩,?_⟩
  unfold W
  exact_mod_cast hw

theorem nontrivial (hn : Hard n) (hq : q ≠ 0) (hd : x ≠ y) (hi : Hit n x y u p q h) :
    p ≠ 0 ∧ n+q^3 ≠ 0 ∧ h ≠ 0 := by
  have hn' : (n:ℚ) ≠ 0 := by
    have h₀ := noncube hn 0
    norm_num at h₀
    exact_mod_cast (Ne.symm h₀)
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by
    intro e
    have he := hi.level
    rw [e] at he
    simp [V] at he
    exact noncube hn q (by exact_mod_cast he)
  have hv : n+q^3 ≠ 0 := by
    intro e
    exact noncube hn (-q) (by linarith)
  refine ⟨hp,hv,?_⟩
  intro e
  subst h
  obtain ⟨_,he,hw,_,hl⟩ := hi
  unfold V at he
  unfold W at hw
  unfold Q P at hl
  have hp' : (p:ℚ)^3+n ≠ 0 := by
    exact_mod_cast (show p^3+n ≠ 0 by intro e;exact noncube hn (-p) (by linarith))
  have hs : (x:ℚ)+y+2*p=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num : (-3:ℚ) ≠ 0) hn') hp')
    linear_combination hw+3*(p:ℚ)*n*he
  apply hd
  apply Int.cast_injective (α:=ℚ)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (3:ℚ) ≠ 0)
    (pow_ne_zero 3 hq'))
  linear_combination hl+3*(n:ℚ)*hs

#print axioms image_iff
#print axioms clear_hit
#print axioms nontrivial

end Center

end ThreeCubesResearch.QC
