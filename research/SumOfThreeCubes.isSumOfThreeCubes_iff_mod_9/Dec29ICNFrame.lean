import Dec29ICNHead

/-! Real weights and polynomial residue data in the same exchange. -/
namespace ThreeCubesResearch.ICN.Part
open Polynomial Filter
variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
  {θ : K} {a b u : R} {h d : ℚ} {E : ℕ → R →+* ℝ} {G : R →+* K[X]}
  {L : ℕ → ℝ} {w : ℝ}

def Relation (a b u : R) (h d : ℚ) : Prop :=
  algebraMap ℚ R h * a^3 + b^3 + algebraMap ℚ R d = a*b*u

theorem Relation.next (p : Relation a b u h d) :
    a*(b*u-algebraMap ℚ R h*a^2)=b^3+algebraMap ℚ R d ∧
    Relation b (b*u-algebraMap ℚ R h*a^2)
      ((b*u-algebraMap ℚ R h*a^2)*u-algebraMap ℚ R h*a*b^2) (h*d) (h*d^2) := by
  unfold Relation at *
  rw [map_mul,map_mul,map_pow]
  constructor
  · linear_combination -p
  · linear_combination (algebraMap ℚ R h)*(algebraMap ℚ R d+
      a*(b*u-algebraMap ℚ R h*a^2))*p

theorem Relation.smaller (p : Relation a b u h d) (e : Tendsto L atTop atTop)
    (hw : 0 < w) (ha : Track L (fun i => E i a) (rho*w))
    (hb : Track L (fun i => E i b) w) :
    Track L (fun i => E i (b*u-algebraMap ℚ R h*a^2)) ((3-rho)*w) := by
  have t := ((hb.pow 3).add_const e (by positivity) d).div ha
  rw [show (↑(3:ℕ):ℝ)*w-rho*w = (3-rho)*w by push_cast;ring] at t
  apply t.congr
  filter_upwards [ha.nz] with i hi
  apply (div_eq_iff hi).mpr
  rw [mul_comm _ (E i a)]
  simpa using congrArg (E i) p.next.1.symm

theorem Relation.trace (p : Relation a b u h d) (e : Tendsto L atTop atTop)
    (hw : 0 < w) (ha : Track L (fun i => E i a) (rho*w))
    (hb : Track L (fun i => E i b) w) (hh : h≠0) :
    Track L (fun i => E i u) ((2*rho-1)*w) := by
  have hp := rho_pos
  have h₁ : (↑(3:ℕ):ℝ)*w < 0 + 3*(rho*w) := by
    norm_num
    nlinarith [rho_bounds.1]
  have hc := Track.const (show (h:ℝ)≠0 by exact_mod_cast hh) L
  have t := ((((hc.mul (ha.pow 3)).add_of_lt (hb.pow 3) e h₁).add_const
      e (by positivity) d).div (ha.mul hb))
  norm_num at t
  rw [show 3*(rho*w)-(rho*w+w)=(2*rho-1)*w by ring] at t
  apply t.congr
  filter_upwards [ha.nz,hb.nz] with i hi hj
  apply (div_eq_iff (mul_ne_zero hi hj)).mpr
  rw [mul_comm (E i u)]
  simpa using congrArg (E i) (show algebraMap ℚ R h * a^3 + b^3 + algebraMap ℚ R d = a*b*u
    from p)

noncomputable def value (j : ℕ) : ℝ := (3-rho)*(left j).1-(left j).2

theorem value_step (j : ℕ) : value (j+1) = (3-rho)*value j := by
  simp only [value,left_succ]
  push_cast
  linear_combination -((left j).1:ℝ)*rho_eq

theorem value_pos (j : ℕ) : 0 < value j := by
  induction j with
  | zero => simpa [value,left] using sub_pos.mpr rho_bounds.2
  | succ j ih => rw [value_step]; exact mul_pos (sub_pos.mpr rho_bounds.2) ih

theorem value_right (j : ℕ) : (2*rho-1)*value j = rho*(right j).1-(right j).2 := by
  simp only [value,right]
  push_cast
  linear_combination -2*((left j).1:ℝ)*rho_eq

structure Frame (E : ℕ → R →+* ℝ) (L : ℕ → ℝ) (G : R →+* K[X])
    (θ : K) (j : ℕ) (a b u : R) (h d : ℚ) : Prop where
  rel : Relation a b u h d
  hn : h≠0
  dn : d≠0
  wa : Track L (fun i => E i a) (rho*value j)
  wb : Track L (fun i => E i b) (value j)
  da : ((G a).natDegree:ℤ) ≤ (left j).2
  db : Head θ (G b) (left j).2 ((left j).2-(left j).1)
  du : Head θ (G u) ((left j).1-(left j).2) (-(left j).1)

theorem Frame.move {j : ℕ} (f : Frame E L G θ j a b u h d) (t : θ ≠ 0)
    (e : Tendsto L atTop atTop) :
    ∃ a' b' u' h' d', Frame E L G θ (j+1) a' b' u' h' d' := by
  have z := f.rel.next.2
  have hp := f.rel.smaller e (value_pos _) f.wa f.wb
  rw [←value_step] at hp
  have hs := Head.step (h:=(h:K)) t (left_bounds j).2.2 f.da f.db f.du
  have eq : rho*value (j+1)=value j := by
    rw [value_step]
    linear_combination -(value j)*rho_eq
  refine ⟨_,_,_,_,_,z,mul_ne_zero f.hn f.dn,mul_ne_zero f.hn (pow_ne_zero _ f.dn),
    by rw [eq]; exact f.wb,hp,?_,?_,?_⟩
  · rw [left_succ,f.db.deg]
    linarith [(left_bounds j).1,(left_bounds j).2.2]
  · simpa [left_succ] using hs.1
  · simpa [left_succ] using hs.2

#print axioms Frame.move
#print axioms Relation.trace
#print axioms value_right
end ThreeCubesResearch.ICN.Part
