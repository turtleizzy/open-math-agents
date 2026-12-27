import Dec26CuspForm

/-! Infinitely many lift parameters on one fiber, with two identities
preserved by an integral change of variables. -/
namespace ThreeCubesResearch.CuspIndex

variable {n s F G c q k h z d u : ℤ}

def Pair (s F G z d c k u : ℤ) : Prop :=
  c^2=12*s*(F*k-z) ∧ F*u+c*z= -3*s*d ∧
  F*u^2+2*c*z*u+12*s*k*z^2= -3*s*G

theorem form_rewrite (e : c^2=12*s*q) :
    form s F c q k h =
      -(F*(h-c*k)^2+2*c*(F*k-q)*(h-c*k)+12*s*k*(F*k-q)^2) := by
  unfold form
  linear_combination (2*F*k^2-k*q)*e

theorem shift (he : Pair s F G z d c k u) (w : ℤ) :
    Pair s F G z d (c-12*s*F*w) (k-2*c*w+12*s*F*w^2) (u+12*s*z*w) := by
  obtain ⟨a,b,e⟩ := he
  unfold Pair
  refine ⟨?_,?_,?_⟩
  · linear_combination a
  · linear_combination b
  · linear_combination e

theorem square_sub (hg : G ∣ 4*F^2) (hq : G ∣ 4*q^2) (k : ℤ) :
    G ∣ 4*(F*k-q)^2 := by
  have h : G ∣ 4*F*q := by
    apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [show (4*F*q)^2=(4*F^2)*(4*q^2) by ring,sq G]
    exact mul_dvd_mul hg hq
  obtain ⟨x,hx⟩ := hg
  obtain ⟨y,hy⟩ := hq
  obtain ⟨v,hv⟩ := h
  exact ⟨x*k^2-2*v*k+y,by linear_combination k^2*hx-2*k*hv+hy⟩

theorem get_pair (hs : s≠0) (hm : s^3≠4*n) (e : s^3+3*s*d^2+4*z^3=4*n) :
    ∃ F G c k u : ℤ, F*G=s^3-4*n ∧ G ∣ 4*F^2 ∧ G ∣ 4*z^2 ∧
      Pair s F G z d c k u := by
  obtain ⟨F,G,c,q,k,h,ef,hg,hq,hc,rfl,hd,hf⟩ := factor hs hm e
  rw [form_rewrite hc] at hf
  exact ⟨F,G,c,k,h-c*k,ef,hg,square_sub hg hq k,
    by simpa only [sub_sub_cancel] using hc,
    by linear_combination hd,by linear_combination -hf⟩

theorem recover_level (hs : s≠0) (ef : F*G=s^3-4*n) (he : Pair s F G z d c k u) :
    s^3+3*s*d^2+4*z^3=4*n := by
  obtain ⟨a,b,e⟩ := he
  apply mul_left_cancel₀ (show 3*s≠0 by positivity)
  linear_combination F*e-(F*u+c*z-3*s*d)*b+z^2*a-3*s*ef

#print axioms form_rewrite
#print axioms shift
#print axioms get_pair
#print axioms recover_level

end ThreeCubesResearch.CuspIndex
