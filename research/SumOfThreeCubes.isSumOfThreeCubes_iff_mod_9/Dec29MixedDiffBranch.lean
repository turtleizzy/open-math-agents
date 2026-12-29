import Dec29MixedDiffSquare
import Dec29FiniteDiffCentered

/-! Comparing the chosen root of a varying congruence with an integral Taylor polynomial. -/
namespace ThreeCubesResearch.MixedDiff

open Polynomial XS.Tri

variable {n : ℕ} {A B c x b t u : ℤ}

lemma normalize (hn : 0 < n) (hb : ¬ (3:ℤ) ∣ B) (hc : ¬ (3:ℤ) ∣ c) :
    ∃ x : ℤ, Exact 1 x ∧ (3:ℤ)^n ∣ B*x+3*c := by
  obtain ⟨z,hz⟩ := (FiniteDiff.unit_cast _ hb n).exists_right_inv
  let y : ℤ := (((-c:ℤ) : ZMod (3^n)) * z).val
  have he : (3:ℤ)^n ∣ B*y+c := by
    have h : ((B*y+c:ℤ):ZMod (3^n)) = 0 := by
      unfold y
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination -(c:ZMod (3^n))*hz
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  have hy : ¬ (3:ℤ) ∣ y := by
    intro h
    have hh := (dvd_pow_self (3:ℤ) hn.ne').trans he
    exact hc ((dvd_add_right (dvd_mul_of_dvd_right h B)).mp hh)
  obtain ⟨w,hw⟩ := he
  exact ⟨3*y,⟨y,by ring,hy⟩,3*w,by linear_combination 3*hw⟩

lemma eval_congr {P R : ℤ[X]} (sq : P^2-C (b^2)*(1-X)=X^(n+1)*R)
    (hx : (3:ℤ) ∣ x) (i : ℕ) :
    (3:ℤ)^n ∣ P.eval (x*i)^2-b^2*(1-x*i) := by
  have e := congrArg (fun p : ℤ[X] => p.eval (x*i)) sq
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X,eval_one] at e
  rw [e]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_left hx (i:ℤ)) n).trans (pow_dvd_pow _ (by omega))) _

lemma compare {p : ℤ} (i : ℕ) (ha : ¬(3:ℤ) ∣ A) (hb : ¬(3:ℤ) ∣ b)
    (ht : (3:ℤ) ∣ t-1) (hu : (3:ℤ) ∣ u-1) (hp : (3:ℤ) ∣ p-b)
    (e : (3:ℤ)^n ∣ B+3*c*i-A*t^2) (e0 : (3:ℤ)^n ∣ B-A*u^2)
    (hg : (3:ℤ)^n ∣ B*x+3*c) (hs : (3:ℤ)^n ∣ p^2-b^2*(1-x*i)) :
    (3:ℤ)^n ∣ b*t-u*p := by
  have h1 : ¬(3:ℤ) ∣ b*t+u*p := by
    have h2 := dvd_mul_of_dvd_right ht b
    have h3 := dvd_mul_of_dvd_left hu p
    rw [mul_sub,mul_one] at h2
    rw [sub_mul,one_mul] at h3
    omega
  apply cancel_pow h1
  apply cancel_pow ha
  obtain ⟨w,hw⟩ := e
  obtain ⟨a,h0⟩ := e0
  obtain ⟨v,hv⟩ := hg
  obtain ⟨r,hr⟩ := hs
  exact ⟨-b^2*w+b^2*v*i+b^2*(1-x*i)*a-A*u^2*r,
    by linear_combination -b^2*hw+b^2*i*hv+b^2*(1-x*i)*h0-A*u^2*hr⟩

#print axioms normalize
#print axioms compare

end ThreeCubesResearch.MixedDiff
