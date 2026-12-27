import Dec27TripHeight

/-! From a rational input of the contact formula to the discrete height bounds. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

theorem monic_pair {c d : ℤ} (s : ℚ)
    (h : s*(s^2+c)=d) : ∃ M : ℤ, s=M := by
  let p := s.num
  let q : ℤ := s.den
  have hc : IsCoprime p q := s.isCoprime_num_den
  have hq : 0 < q := by unfold q;exact_mod_cast s.den_pos
  have hp : (p:ℚ)=s*q := by
    apply (div_eq_iff (by exact_mod_cast hq.ne' : (q:ℚ)≠0)).mp
    unfold p q
    push_cast
    exact s.num_div_den
  have hi : p*(p^2+c*q^2)=d*q^3 := by
    have hr : (p:ℚ)*(p^2+c*(q:ℚ)^2)=d*(q:ℚ)^3 := by
      rw [hp]
      linear_combination (q:ℚ)^3*h
    exact_mod_cast hr
  have u : q∣p^3 := ⟨d*q^2-p*c*q,by linear_combination hi⟩
  have eq : q=1 := by
    rcases Int.isUnit_iff.mp (hc.symm.pow_right.isUnit_of_dvd u) with ht|ht <;> omega
  exact ⟨p,by simpa [eq] using hp.symm⟩

structure Contact (n : ℤ) (a s w : ℚ) (S W : ℤ) : Prop where
  level : 0 < n
  pair : s≠0
  diff : w≠0
  source : 4*((n:ℚ)-a^3)=s*(s^2+3*w^2)
  add : S * denom (n:ℚ) a s w=sumNum (n:ℚ) s w
  sub : 3*a^3 * denom (n:ℚ) a s w * W=diffNum (n:ℚ) a s w
  regular : denom (n:ℚ) a s w ≠ 0

variable {n h A t S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.cleared (hp : 0 < h) (hc : IsCoprime A h)
    (ha : a*h=A) (hw : w=t) :
    ∃ M : ℤ, s*h=M ∧ Row n h A M t S W := by
  subst w
  have hh : (h:ℚ)≠0 := by exact_mod_cast hp.ne'
  have e : 4*((n:ℚ)*h^3-A^3)=(s*h)*((s*h)^2+3*h^2*(t:ℚ)^2) := by
    rw [←ha]
    linear_combination (h:ℚ)^3*r.source
  obtain ⟨M,hm⟩ := monic_pair (c:=3*h^2*t^2) (d:=4*(n*h^3-A^3)) (s*h)
    (by push_cast;exact e.symm)
  refine ⟨M,hm,r.level,hp,hc,?_,?_,?_,?_,?_⟩
  · rw [hm] at e
    exact_mod_cast e
  · exact_mod_cast (show (M:ℚ)≠0 by rw [←hm];exact mul_ne_zero r.pair hh)
  · exact_mod_cast r.diff
  · have hf := r.add
    unfold denom sumNum at hf
    have ho : (S:ℚ)*(3*n*h*(M:ℚ)^2+(5*n*(h:ℚ)^3-4*(A:ℚ)^3)*t^2)=
        12*n*(n*(h:ℚ)^3-A^3) := by
      rw [←ha,←hm]
      linear_combination (h:ℚ)^3*hf-3*n*(h:ℚ)^3*r.source
    unfold delta
    exact_mod_cast ho
  · have hf := r.sub
    unfold denom diffNum at hf
    have ho : 3*(A:ℚ)^3*(3*n*h*(M:ℚ)^2+(5*n*(h:ℚ)^3-4*(A:ℚ)^3)*t^2)*W =
        t*(9*(A:ℚ)^3*n*h*M^2+(11*(A:ℚ)^3*n*h^3-8*(A:ℚ)^6-8*(n:ℚ)^2*h^6)*t^2) := by
      rw [←ha,←hm]
      linear_combination (h:ℚ)^6*hf
    unfold delta
    exact_mod_cast ho

#print axioms Contact.cleared

end Return
end ThreeCubesResearch.NormPell.Trip
