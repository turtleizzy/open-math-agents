import Dec27TripOutput
import Dec26MATripBound

/-! Displacement identities for an arbitrary rational input. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

structure Shift (n A h g k T S W : ℤ) : Prop where
  level : 0 < n
  pos : 0 < h
  base : IsCoprime A h
  cop : IsCoprime g k
  diff : g≠0
  sq : 3*n*k^2*T= -(A^3+n*h^3)*S*g^2
  lin : 3*A^3*(n*h^3-A^3)*(g-k*W)=(A^3-2*n*h^3)*g*T

variable {n A h g k Z S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

omit r in
theorem Contact.delta (hz : a^2*denom (n:ℚ) a s w*Z=thirdNum (n:ℚ) a s w) :
    denom (n:ℚ) a s w*(a^2*(Z-a))= -4*((n:ℚ)-a^3)*(a^3+n)*w^2 := by
  unfold denom thirdNum at hz
  unfold denom
  linear_combination hz

theorem Contact.move (hp : 0<h) (hk : 0<k) (hc : IsCoprime A h) (hg : IsCoprime g k)
    (ha : a*h=A) (hw : w*k=g)
    (hz : a^2*denom (n:ℚ) a s w*Z=thirdNum (n:ℚ) a s w) :
    Shift n A h g k (A^2*(h*Z-A)) S W := by
  have hf : 4*((n:ℚ)-a^3)=s*(s^2+3*w^2) := r.source
  have hq := Trip.clear hf rfl r.regular (Contact.delta hz)
    (show (g:ℚ)=k*w by rw [mul_comm,hw]) ((mul_comm _ _).trans r.add) r.sub
  refine ⟨r.level,hp,hc,hg,?_,?_,?_⟩
  · have hkn : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
    exact_mod_cast (show (g:ℚ)≠0 by rw [←hw];exact mul_ne_zero r.diff hkn)
  · have e : 3*(n:ℚ)*k^2*(A^2*((h:ℚ)*Z-A))= -((A:ℚ)^3+n*h^3)*S*g^2 := by
      rw [←ha]
      linear_combination (h:ℚ)^3*hq.1
    exact_mod_cast e
  · have e : 3*(A:ℚ)^3*(n*(h:ℚ)^3-A^3)*(g-k*(W:ℚ))=
        ((A:ℚ)^3-2*n*h^3)*g*(A^2*((h:ℚ)*Z-A)) := by
      rw [←ha]
      linear_combination (h:ℚ)^6*hq.2
    exact_mod_cast e

#print axioms Contact.move

end Return
end ThreeCubesResearch.NormPell.Trip
