import Dec29ICNWeight
import Dec29ICNFinite

/-! Forward exchanges make arbitrarily small positive exponents.
A common divisor on the original sequence has subpower growth. -/
namespace ThreeCubesResearch.ICN
open Filter Real
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ B] [Module.Finite ℚ B]
  {L : ℕ → ℝ} {e : ℕ → A →+* ℤ}

theorem smaller_track {a b r : A} {h d : ℤ} {w : ℝ}
    (he : ∀ i, wall h d (e i a) (e i b) (e i r))
    (hL : Tendsto L atTop atTop) (hw : 0 < w)
    (ha : Track L (fun i => e i a) (rho*w)) (hb : Track L (fun i => e i b) w) :
    Track L (fun i => e i (b*r-h*a^2)) ((3-rho)*w) := by
  have ht := (((hb.pow 3).add_const hL (by positivity) d).div ha)
  have eq : (↑(3:ℕ):ℝ)*w-rho*w = (3-rho)*w := by push_cast; ring
  rw [eq] at ht
  apply ht.congr
  filter_upwards [ha.nz] with i hi
  apply (div_eq_iff hi).mpr
  rw [map_sub,map_mul,map_mul,map_pow,map_intCast,Int.cast_id]
  have hq := (forward (he i)).1
  exact_mod_cast hq.symm.trans (mul_comm _ _)

theorem small_functions (k : ℕ) {a b r : A} {h d : ℤ} {w : ℝ}
    (he : ∀ i, wall h d (e i a) (e i b) (e i r))
    (hL : Tendsto L atTop atTop) (hw : 0 < w)
    (ha : Track L (fun i => e i a) (rho*w)) (hb : Track L (fun i => e i b) w) :
    ∃ x : A, Track L (fun i => e i x) ((3-rho)^k*w) := by
  induction k generalizing a b r h d w with
  | zero => exact ⟨b,by simpa using hb⟩
  | succ k ih =>
    let c := b*r-h*a^2
    let u := c*r-h*a*b^2
    have hj : ∀ i, wall (h*d) (h*d^2) (e i b) (e i c) (e i u) := by
      intro i
      simpa only [u,c,map_sub,map_mul,map_pow,map_intCast,Int.cast_id] using
        (forward (he i)).2
    have wc : 0 < (3-rho)*w := mul_pos (sub_pos.mpr rho_bounds.2) hw
    have eq : rho*((3-rho)*w)=w := by linear_combination -w*rho_eq
    have t := ih hj wc (by rw [eq]; exact hb) (smaller_track he hL hw ha hb)
    rwa [pow_succ,mul_assoc]

structure Cusp (e : ℕ → A →+* ℤ) (L : ℕ → ℝ) (a b : A) : Prop where
  large : Tendsto L atTop atTop
  left : Track L (fun i => e i a) rho
  right : Track L (fun i => e i b) 1
  eqn : ∃ (h d : ℤ) (r : A), ∀ i, wall h d (e i a) (e i b) (e i r)

variable {a b P Q : A} {g : A →+* B}

theorem Cusp.gcd_subpower (c : Cusp e L a b) (u : Clears P Q g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ m : ℤ, m ∣ e i P → m ∣ e i Q →
      m ≠ 0 ∧ log m < ε * L i := by
  have hp : 0 < 3-rho := sub_pos.mpr rho_bounds.2
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le
    (show 3-rho < 1 by linarith [rho_bounds.1])).const_mul (Module.finrank ℚ B:ℝ)
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const (show (Module.finrank ℚ B:ℝ)*0 < ε by simpa)).exists
  obtain ⟨h,d,r,he⟩ := c.eqn
  obtain ⟨x,hx⟩ := small_functions k he c.large one_pos (by simpa using c.left) c.right
  rw [mul_one] at hx
  exact u.small c.large hx (pow_pos hp k) hk

theorem Cusp.not_dvd (c : Cusp e L a b) (u : Clears P Q g)
    {S : Finset (ℤ × ℤ)} (ao : Outer S) (hd : ∃ p ∈ S, p ≠ (0,0))
    {C : ℤ × ℤ → ℝ} (hc : ∀ u ∈ S, C u ≠ 0)
    (hq : ∀ i, laurent S C (e i a) (e i b) = e i Q) :
    ∀ᶠ i in atTop, ¬ e i Q ∣ e i P := by
  obtain ⟨w,hw,ht⟩ := laurent_positive ao hd hc c.large c.left c.right
  have hup := c.gcd_subpower u (half_pos hw)
  have hlo := ht.lower c.large (half_lt_self hw)
  filter_upwards [hup,hlo] with i hi hj
  rw [hq] at hj
  intro hdiv
  exact (hi _ hdiv (dvd_refl _)).2.not_ge hj.le

#print axioms smaller_track
#print axioms small_functions
#print axioms Cusp.gcd_subpower
#print axioms Cusp.not_dvd
end ThreeCubesResearch.ICN
