import Dec30NXRoot

/-! The ordered integral factors of an exact hit on the root branch. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

structure Exact (n B v u w t r : ℤ) : Prop where
  hb : 0<B
  hv : 0<v
  ord : u ≤ w
  sum : u+w=B^3*v
  diff : w-u=r*t
  level : n=t^3+u*v*w
  dv : B ∣ 2*r^2*v-9*t

variable {n B v u w t r x c A : ℤ}

private theorem factors (h : Row n x c A r B) (hv : 0<v) (e : c=B^2*v)
    (hh : 9*B*A=r*(2*r^2*v-9*t))
    (q : 4*n=4*t^3+v*((B^3*v)^2-(r*t)^2)) (ord : 0≤r*t) :
    ∃ u w, Exact n B v u w t r := by
  have dv := h.cop.dvd_of_dvd_mul_left (show B ∣ r*(2*r^2*v-9*t) from
    ⟨9*A,by linear_combination -hh⟩)
  obtain ⟨z,hz⟩ := h.parity.dvd
  rw [e] at hz
  have dp : (2:ℤ) ∣ B^3*v-r*t := by
    exact ⟨B*z+r^3*v-5*r*t-4*B*A,by linear_combination B*hz+hh⟩
  obtain ⟨u,hu⟩ := dp
  let w := u+r*t
  refine ⟨u,w,h.hb,hv,by unfold w;omega,by unfold w;omega,by unfold w;ring,?_,dv⟩
  rw [show B^3*v=2*u+r*t by omega] at q
  unfold w
  linarith only [q]

theorem Row.extract (h : Row n x c A r B) :
    ∃ v u w t r₀, c=B^2*v ∧ 4*n-c^3=t^2*(t+3*x) ∧ Exact n B v u w t r₀ := by
  obtain ⟨v,hv,e,hr⟩ := h.factor
  obtain ⟨t,_,hh,eq,q⟩ := h.translate e hr
  rcases le_total 0 (r*t) with g|g
  · obtain ⟨u,w,f⟩ := factors h hv e hh q g
    exact ⟨v,u,w,t,r,e,eq,f⟩
  have hh' : 9*B*(-A)=(-r)*(2*(-r)^2*v-9*t) := by linear_combination -hh
  have q' : 4*n=4*t^3+v*((B^3*v)^2-((-r)*t)^2) := by linear_combination q
  obtain ⟨u,w,f⟩ := factors h.swap hv e hh' q' (by rw [neg_mul];omega)
  exact ⟨v,u,w,t,-r,e,eq,f⟩

theorem Exact.unzero (h : Exact n B v u w t r)
    (hn : ∀ a : ℤ, n≠a^3) : u≠0 := by
  intro e
  exact hn t (by simpa [e] using h.level)

#print axioms Row.extract
#print axioms Exact.unzero
end Root

end ThreeCubesResearch.NX
