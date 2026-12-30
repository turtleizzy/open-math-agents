import Dec30QCSplCross

/-! A rational slope in lowest terms exactly measures the common divisor of the other sum. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

variable {s t i j m n : ℤ}

structure Rate (s t a b c d i j m n : ℤ) : Prop where
  nonzero : j ≠ 0
  cop : IsCoprime i j
  first : s=j*m
  second : t=j*n
  one : a=i*m
  two : b=i*n
  left : j ∣ c
  right : j ∣ d

theorem Rate.cross (h : Rate s t a b c d i j m n) : Cross s t a b c d := by
  obtain ⟨u,e⟩ := h.left
  obtain ⟨v,f⟩ := h.right
  rw [h.first,h.second,h.one,h.two,e,f]
  exact ⟨i*u,i*v,by ring,by ring,by ring,by ring⟩

theorem Rate.flip (h : Rate s t a b c d i j m n) : Rate t s b a d c i j n m :=
  ⟨h.nonzero,h.cop,h.second,h.first,h.two,h.one,h.right,h.left⟩

theorem rate_left (hs : s ≠ 0) (e : a*t=b*s) (h : Cross s t a b c d) :
    ∃ i j m n, Rate s t a b c d i j m n := by
  obtain ⟨g,i,j,hg,hc,ha,hj⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hs)
  have gj : j ≠ 0 := left_ne_zero_of_mul (hj ▸ hs : j*(g:ℤ) ≠ 0)
  have gp : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have co := Int.isCoprime_iff_gcd_eq_one.mpr hc
  rw [ha,hj] at e
  have p : i*t=j*b := by apply mul_right_cancel₀ gp; linear_combination e
  have u : j ∣ t := co.symm.dvd_of_dvd_mul_left ⟨b,p⟩
  obtain ⟨n,ht⟩ := u
  have hb : b=i*n := by rw [ht] at p; apply mul_left_cancel₀ gj; linear_combination -p
  obtain ⟨w,v,f,r,_,_⟩ := h
  rw [ha,hj] at f r
  refine ⟨i,j,g,n,gj,co,hj,ht,ha,hb,?_,?_⟩
  · apply co.symm.dvd_of_dvd_mul_left
    exact ⟨w,by apply mul_right_cancel₀ gp; linear_combination f⟩
  apply co.symm.dvd_of_dvd_mul_left
  exact ⟨v,by apply mul_right_cancel₀ gp; linear_combination r⟩

theorem rate (nz : s ≠ 0 ∨ t ≠ 0) (e : a*t=b*s) (h : Cross s t a b c d) :
    ∃ i j m n, Rate s t a b c d i j m n := by
  rcases nz with hs|ht
  · exact rate_left hs e h
  obtain ⟨u,v,f,g,p,q⟩ := h
  obtain ⟨i,j,m,n,l⟩ := rate_left (c:=d) (d:=c) ht e.symm ⟨v,u,q,p,g,f⟩
  exact ⟨i,j,n,m,l.flip⟩

#print axioms Rate.cross
#print axioms rate

end Spl

end ThreeCubesResearch.QC
