import Dec26RemOdd
import Dec26RemSeed

/-! Integral lifting for the even branch using the primitive residue
modulo (s³−12N)/4 together with the two congruences modulo four. -/
namespace ThreeCubesResearch.CuspRem.Parity

variable {m N x s v k z w : ℤ}

theorem even_seed (hx : Odd x) (hy : Odd (s-x)) (hz : Odd z)
    (he : 3*N=x^3+(s-x)^3+z^3) (hF : s^3-12*N=4*m)
    (hc : IsCoprime m (6*s)) (hZ : z=m*k-3*s*v^2) (hs : 2∣s) :
    ∃ a b c g : ℤ, Odd a ∧ Odd b ∧ 3*a+s*b=1 ∧ P N a b c s=z ∧
      6*a+b*s+c*s^2=6*v+m*g := by
  have h3 : ¬3∣s := by
    rintro ⟨r,hr⟩
    have h₀ : 3∣4*m := ⟨9*r^3-4*N,by rw [←hF,hr];ring⟩
    exact Int.prime_three.not_isUnit (hc.isUnit_of_dvd'
      ((Int.prime_three.dvd_mul.mp h₀).resolve_left (by decide)) ⟨2*s,by ring⟩)
  have h4 := (factors hc).1
  have h2 : IsCoprime m (2*s) := by
    rw [show 6*s=3*(2*s) by ring] at hc
    exact hc.of_mul_right_right
  obtain ⟨i,j,hj⟩ := h2
  let t := 2*(j*(2-s-6*v))+1
  let g := i*(2-s-6*v)
  have ht : 2-s*t=6*v+m*g := by
    unfold t g
    linear_combination -(2-s-6*v)*hj
  have ho : Odd t := ⟨_,rfl⟩
  have h : 4*m∣3*z-s^2*t+3*N*t^2+s := by
    apply h4.symm.mul_dvd (mod_four hx hy hz he ho)
    apply h4.dvd_of_dvd_mul_left
    refine ⟨12*k+s*g*(2-s*t+6*v)-4*t^2,?_⟩
    linear_combination 12*hZ+s*(2-s*t+6*v)*ht-t^2*hF
  obtain ⟨c,hh⟩ := h
  let b := t+s*c
  have hb : Odd b := by
    have hw := hs.mul_right c
    unfold b
    rw [Int.odd_iff] at ho ⊢
    omega
  have hu : 3∣1-s*b := by
    apply (Int.prime_three.coprime_iff_not_dvd.mpr h3).dvd_of_dvd_mul_left
    refine ⟨-(z+N*t^2+4*N*c),?_⟩
    unfold b
    linear_combination hh-c*hF
  obtain ⟨a,ha⟩ := hu
  have ha' : Odd a := by
    have hw := hs.mul_right b
    rw [Int.odd_iff]
    omega
  refine ⟨a,b,c,g,ha',hb,by linear_combination -ha,?_,?_⟩
  · apply mul_left_cancel₀ (by decide : (-12:ℤ)≠0)
    rw [←second_scale,show 6*a=2-2*s*b by linear_combination -2*ha]
    unfold b second
    linear_combination 4*hh-4*c*hF
  · unfold b at ha ⊢
    linear_combination ht-2*ha

theorem even_make (hx : Odd x) (hy : Odd (s-x)) (hz : Odd z)
    (he : 3*N=x^3+(s-x)^3+z^3) (hco : IsCoprime (s^3-12*N) z) :
    ∃ a b c e : ℤ, 3*a+s*b=1 ∧ P N a b c s=z ∧
      Q N a b c s+e*(s^3-12*N)=3*(2*x-s) ∧ quartic N a b c e s=0 := by
  obtain ⟨m,v,k,w,hF,hZ,hD,hc,hn,hs⟩ := setup hx hy hz he hco
  obtain ⟨a,b,c,g,ha,hb,ha',hp,hv⟩ := even_seed hx hy hz he hF hc hZ hs
  have ht : 4*m∣3*(2*x-s)-Q N a b c s := by
    apply (factors hc).1.symm.mul_dvd
    · have hf := Q_four (a:=a) (c:=c) hb hn hs
      rw [Int.odd_iff] at hx ha
      omega
    apply (factors hc).2.1.dvd_of_dvd_mul_left
    rw [mul_sub,←third_scale]
    obtain ⟨l,hl⟩ := third_rem (12*N) (6*a) b c s
    rw [hF,hv] at hl
    refine ⟨4*l-36*w-72*v*k-s*g*((6*v+m*g)^2+(6*v+m*g)*(6*v)+(6*v)^2),?_⟩
    linear_combination 36*hD+hl-72*v*hZ
  obtain ⟨e,eq⟩ := ht
  have hq : Q N a b c s+e*(s^3-12*N)=3*(2*x-s) := by
    rw [hF]
    linear_combination -eq
  refine ⟨a,b,c,e,ha',hp,hq,?_⟩
  have hf : s^3-12*N≠0 := by
    intro bad
    have h0 : m=0 := by omega
    exact Int.prime_two.not_isUnit (hc.isUnit_of_dvd' (h0 ▸ dvd_zero _) ⟨3*s,by ring⟩)
  have h := quartic_eq N a b c e s
  rw [hp,hq] at h
  apply mul_left_cancel₀ hf
  linear_combination -12*he-h

#print axioms even_seed
#print axioms even_make

end ThreeCubesResearch.CuspRem.Parity
