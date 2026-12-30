import Dec30IXCrossBasis

/-! Forward and backward moves on a sufficiently large seed. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 800000

variable {r q : ℤ}

private theorem act (a b : ℤ) (e : Frame r q)
    (eq : a^2-202929*b^2=1) (am : a%9=1) (bm : b%6=0)
    (hr : 0 < a*r+b*q) (hq : 0 < a*q+202929*b*r) :
    Frame (a*r+b*q) (a*q+202929*b*r) := by
  obtain ⟨_,_,e,r6,q9⟩ := e
  obtain ⟨s,es⟩ : ∃ s : ℤ, b=6*s := ⟨b/6,by omega⟩
  have ao : a%2=1 := by
    by_contra h
    obtain ⟨t,et⟩ : ∃ t : ℤ, a=2*t := ⟨a/2,by omega⟩
    rw [et,es] at eq
    ring_nf at eq
    omega
  refine ⟨hr,hq,?_,?_,?_⟩
  · linear_combination (q^2-202929*r^2)*eq + e
  · obtain ⟨t,et⟩ : ∃ t : ℤ, a=2*t+1 := ⟨a/2,by omega⟩
    obtain ⟨p,ep⟩ : ∃ p : ℤ, r=6*p+3 := ⟨r/6,by omega⟩
    rw [et,es,ep]
    ring_nf
    omega
  · obtain ⟨t,et⟩ : ∃ t : ℤ, a=9*t+1 := ⟨a/9,by omega⟩
    rw [et,es]
    ring_nf
    omega

theorem neighbors (u : Move) (e : Frame r q) (h : 13678328*u.a^2 < r^2) :
    Good (index (u.a*r+u.b*q)) ∧ Good (index (u.a*r-u.b*q)) := by
  have ha := u.pa
  have hb := u.pb
  have hr := e.pr
  have hq := e.pq
  have r1 : 0 < u.a*r+u.b*q := by positivity
  have q1 : 0 < u.a*q+202929*u.b*r := by positivity
  have r2 : 0 < u.a*r-u.b*q := by
    refine pos_of_mul_pos_left (b := u.a*r+u.b*q) ?_ r1.le
    have w : (u.a*r-u.b*q)*(u.a*r+u.b*q) = r^2+13678328*u.b^2 := by
      linear_combination r^2*u.eqn - u.b^2*e.eqn
    rw [w]
    positivity
  have q2 : 0 < u.a*q-202929*u.b*r := by
    refine pos_of_mul_pos_left (b := u.a*q+202929*u.b*r) ?_ q1.le
    have w : (u.a*q-202929*u.b*r)*(u.a*q+202929*u.b*r) =
        202929*r^2-13678328*u.a^2 := by
      linear_combination 202929*r^2*u.eqn + u.a^2*e.eqn
    rw [w]
    nlinarith only [h,sq_nonneg r]
  refine ⟨(act u.a u.b e u.eqn u.amod u.bmod r1 q1).good, ?_⟩
  have hm := u.bmod
  simpa [sub_eq_add_neg] using (act u.a (-u.b) e (by simpa using u.eqn)
    u.amod (by omega) (by simpa [sub_eq_add_neg] using r2)
    (by simpa [sub_eq_add_neg] using q2)).good

#print axioms neighbors

end ThreeCubesResearch.IX.Cross
