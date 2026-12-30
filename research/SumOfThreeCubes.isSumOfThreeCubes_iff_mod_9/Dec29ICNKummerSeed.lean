import Dec29ICNKummerQuartic

/-! Coordinates at the product of two marked rational points. -/

namespace ThreeCubesResearch.ICN.Kummer

def H (b c : ℚ) := b^6+b^3*c^3+c^6

theorem seed_E (b c : ℚ) (h : b^3+c^3≠0) :
    onE (b^3+c^3) (-(2*b*c)/(b^3+c^3)) ((b^3-c^3)/(b^3+c^3)) := by
  unfold onE
  field_simp
  ring

theorem seed_at (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : b^3+c^3≠0) (hH : H b c ≠ 0) :
    let D := b^3+c^3
    let k := D/(b*c)
    let s := (b^3-c^3)/D
    let a := 3*b^2*c^2*D/(H b c)
    let d := (b^3-c^3)*(2*b^3+c^3)*(b^3+2*c^3)/(3*b*c*H b c)
    k^3-D = D*H b c/(b*c)^3 ∧
    a*(k^3-D)=3*k*D ∧ 3*d=s*(a+2*k) := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold H <;> ring

theorem seed_param {n r k s : ℚ} (hk : k ≠ 0) (hD : A n r ≠ 0)
    (h : onE (A n r) (-2/k) s) :
    k^3*Z n r r*(s/A n r)^2=R n r k := by
  unfold onE at h
  rw [show Z n r r = (A n r)^2 by unfold Z A; ring]
  unfold R
  field_simp at h ⊢
  linear_combination h

theorem seed_out {n r k s a d : ℚ} (hk : k ≠ 0) (ha : a ≠ 0)
    (hD : A n r ≠ 0) (h : onE (A n r) (-2/k) s)
    (hm : a*(k^3-A n r)=3*k*A n r) (hd : 3*d=s*(a+2*k)) :
    ((a+d)/2)^3+((a-d)/2)^3+r^3=n := by
  have hz : Z n r r = (A n r)^2 := by unfold Z A; ring
  have hm' : a*M n r r k=3*k*Z n r r := by
    unfold M R
    rw [hz]
    linear_combination A n r * hm
  have hd' : 3*d=s/A n r*(A n r*(a+2*k)-3*a*r^2*(r-r)) := by
    rw [hd]
    field_simp
    ring
  have ho := produce hk ha hD (by rw [hz];exact pow_ne_zero _ hD)
    (seed_param hk hD h) hm' hd'
  simpa using ho

theorem seed_nonzero (b c : ℚ) (hb : b ≠ 0) : H b c ≠ 0 := by
  unfold H
  intro h
  have e : (2*c^3+b^3)^2+3*b^6=0 := by linear_combination 4*h
  have hp : 0 < (2*c^3+b^3)^2+3*b^6 := by positivity
  exact hp.ne' e

#print axioms seed_E
#print axioms seed_at
#print axioms seed_param
#print axioms seed_out
#print axioms seed_nonzero
end ThreeCubesResearch.ICN.Kummer
