import Dec29ICNRun

/-! Positive branch of the Dec29ICN backwards path at coefficients prime to three. -/

namespace ThreeCubesResearch.NX
open ICN

set_option maxHeartbeats 2000000

namespace Exchange

variable {n : ℕ} {p h x y a s : ℤ}

theorem positive_path (n : ℕ) (hp : 2≤p) (hh : 1≤h)
    (ep : (p:F) ≠ 0) (eh : (h:F) ≠ 0) :
    ∃ x y r, Path n p h x y r ∧ 0<x ∧ 0<y := by
  induction n generalizing p h with
  | zero =>
    refine ⟨1,1,h+1+p*h,⟨⟨⟨1,0,by ring⟩,by simp,by simp⟩,?_,
      by decide,by decide,by decide,by decide,by intro f;omega,?_,?_⟩,one_pos,one_pos⟩
    · unfold wall;ring
    · intro _ _
      simp [state,mark]
      ring
    exact fun k => (ep k).elim
  | succ k ih =>
    have ph : p≤p*h := by nlinarith
    have e1 : ((p*h:ℤ):F) ≠ 0 := by push_cast;exact mul_ne_zero ep eh
    have e2 : ((p*h*h:ℤ):F) ≠ 0 := by push_cast;exact mul_ne_zero (mul_ne_zero ep eh) eh
    obtain ⟨x,y,s,v,hx,hy⟩ := ih (p:=p*h) (h:=p*h*h) (by omega) (by nlinarith) e1 e2
    obtain ⟨a,j⟩ := v.adj.first
    have l := v.up hp ph j.symm
    have e := v.adj
    rw [show p*h*(p*h*h)=(p*h)^2*h by ring] at e
    have aj := e.backward (p:=p) (h:=h) rfl j.symm
    obtain ⟨r,tr⟩ := aj.trace
    have w := v.trace
    rw [show p*h*(p*h*h)=(p*h)^2*h by ring] at w
    have ha : 0<a := pos_of_mul_pos_right (show 0<y*a by rw [←j];positivity) hy.le
    obtain ⟨u,t⟩ := backward_trace tr w j.symm ha.ne' hx.ne' hy.ne'
    refine ⟨a,x,r,⟨aj,tr,l.nz,?_,?_,by omega,fun _ => l,?_,fun i => (ep i).elim⟩,ha,hx⟩
    · have := v.high
      omega
    · have h1 := v.high
      have h2 := l.square
      rw [Nat.cast_succ]
      nlinarith
    intro _ _
    rw [state_update ep eh u t]
    have m := v.residue e1 e2
    rw [show p*h*h=p*h^2 by ring] at m
    rw [m,mark]
    push_cast
    rfl

#print axioms positive_path

end Exchange

end ThreeCubesResearch.NX
