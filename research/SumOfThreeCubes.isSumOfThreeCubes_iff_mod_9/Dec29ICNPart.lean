import Dec29ICNLift

/-! Regular approximation of a rational function on a Hesse sequence.
The leading term and the remainder are measured in logarithmic weight. -/
namespace ThreeCubesResearch.ICN.Part
open Polynomial Filter Topology
variable {R K : Type*} [CommRing R] [Field K]
  {a b u P Q A : R} {E : ℕ → R →+* ℝ} {G : R →+* K[X]}
  {L : ℕ → ℝ} {v w : ℝ}

def Approx (E : ℕ → R →+* ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ p : R, Tendsto (fun i => f i - E i p) atTop (𝓝 0)

/-- Dividing a regular approximation by this element preserves approximability. -/
def Usable (E : ℕ → R →+* ℝ) (a : R) : Prop :=
  ∀ f : ℕ → ℝ, Approx E f → Approx E (fun i => f i / E i a)

theorem approx_ring (E : ℕ → R →+* ℝ) (p : R) : Approx E (fun i => E i p) :=
  ⟨p,by simp⟩

theorem Usable.full (f : Full E G b) (hg : ∀ x, G x=0 → b ∣ x)
    (e : Tendsto L atTop atTop) (hb : Track L (fun i => E i b) v) (hv : 0 < v) :
    Usable E b := by
  rintro y ⟨p,hp⟩
  obtain ⟨q,hq,gq⟩ := f (G p)
  obtain ⟨r,hr⟩ := hg (p-q) (by rw [map_sub,gq,sub_self])
  have hi := quotient_zero e (Track.const one_ne_zero L) hb hv
  unfold Small at hq
  refine ⟨r,?_⟩
  have t := (hp.mul hi).add hq
  rw [zero_mul,zero_add] at t
  apply t.congr'
  filter_upwards [hb.nz] with i hn
  have g : E i p - E i q = E i b * E i r := by rw [←map_sub,←map_mul,hr]
  field_simp
  linarith

theorem Usable.one (E : ℕ → R →+* ℝ) : Usable E 1 := by
  intro f hf
  simpa using hf

theorem Usable.mul (ha : Usable E a) (hb : Usable E b) : Usable E (a*b) := by
  intro f hf
  simpa only [map_mul,div_mul_eq_div_div] using hb _ (ha _ hf)

theorem Usable.pow (ha : Usable E a) (k : ℕ) : Usable E (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one E
  | succ k ih => rw [pow_succ];exact ih.mul ha

theorem Usable.rat [Algebra ℚ R] (E : ℕ → R →+* ℝ) (k : ℚ) :
    Usable E (algebraMap ℚ R k) := by
  rintro f ⟨p,hp⟩
  exact ⟨p * algebraMap ℚ R k⁻¹,by simpa [div_eq_mul_inv,sub_mul] using hp.div_const k⟩

theorem Usable.rational (a : Usable E A) (e : Tendsto L atTop atTop) {z : ℝ}
    (hp : Track L (fun i => E i P) z)
    (hq : Track L (fun i => E i Q) w)
    (ha : Track L (fun i => E i A) w)
    (hb : Track L (fun i => E i (A-Q)) v) (h : v < w) :
    Approx E (fun i => E i P / E i Q) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((z-w)/(w-v))
  have g := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  have err := quotient_zero e (hp.mul (hb.pow k)) (hq.mul (ha.pow k)) (by linarith)
  let S := ∑ i ∈ Finset.range k, A^i*(A-Q)^(k-1-i)
  have eq : S*Q=A^k-(A-Q)^k := by
    simpa [S] using geom_sum₂_mul A (A-Q) k
  obtain ⟨r,hr⟩ := a.pow k _ (approx_ring E (P*S))
  refine ⟨r,?_⟩
  have t := err.add hr
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [ha.nz,hq.nz] with i hn hm
  have gt := congrArg (E i) eq
  rw [map_mul,map_sub,map_pow,map_pow] at gt
  rw [map_mul,map_pow]
  field_simp
  linear_combination E i P * gt

#print axioms Usable.full
#print axioms Usable.rational
#print axioms Usable.mul
#print axioms Usable.rat
end ThreeCubesResearch.ICN.Part
