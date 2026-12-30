import Dec30QCDrawLoss

/-! A weighted estimate for each individual modulus, uniform in the sampler length. -/
namespace ThreeCubesResearch.QC

namespace Draw

variable {ε : ℝ} {n : ℕ}

theorem one (hn : 0 < n) : 1 ≤ (n:ℝ) := by exact_mod_cast hn

theorem loss_bound (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (loss n:ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : 0 < k := by exact_mod_cast (lt_trans (show (0:ℝ) < 1/ε by positivity) hk)
  have kp' : 0 < (k:ℝ) := by positivity
  have f : 1/(k:ℝ) ≤ ε := (div_le_iff₀ kp').mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hk).le)
  let b := ((24*k)^k)^(48^k)
  have bp : 0 < b := by unfold b; positivity
  refine ⟨(b:ℝ)^(1/(k:ℝ)),by positivity,fun n hn => ?_⟩
  have t : (loss n:ℝ)^k ≤ (b:ℝ)*n := by exact_mod_cast loss_power kp hn
  calc
    _ = ((loss n:ℝ)^k)^(1/(k:ℝ)) := by
      rw [← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel kp'.ne',Real.rpow_one]
    _ ≤ ((b:ℝ)*n)^(1/(k:ℝ)) := Real.rpow_le_rpow (by positivity) t (by positivity)
    _ = _ := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one hn) f)
      (by positivity)

noncomputable def cutoff (β : ℝ) (q : ℕ) := ⌊(q:ℝ)^β⌋₊

theorem cutoff_le (β : ℝ) (q : ℕ) : (cutoff β q:ℝ) ≤ (q:ℝ)^β :=
  Nat.floor_le (by positivity)

theorem exponent_identity {β a ε : ℝ} (e : a+3*β+3*ε = 2) {x : ℝ} (hx : 0 < x) :
    x^ε * (x^β)^3 * x^a = x^(-2*ε)*x^2 := by
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,← Real.rpow_add hx,
    ← Real.rpow_natCast x 2,← Real.rpow_add hx]
  congr 1
  push_cast
  linarith

theorem thin_bound {m : ℤ} (A : Anchor m) {a β : ℝ} (he : 0 < ε)
    (e : a+3*β+3*ε = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Pack A) (w : K.Plan) (q L : ℕ), 0 < q → q ∣ L →
    ((w.thin L q (cutoff β q)).card:ℝ) * (q:ℝ)^a ≤
      C * Fintype.card (K.Sample L) * (q:ℝ)^(-2*ε) := by
  obtain ⟨C,cp,hC⟩ := loss_bound he
  have bp := A.pos
  refine ⟨27 * C * (A.B:ℝ)^8,by positivity,?_⟩
  intro K w q L hq dl
  let D := cutoff β q
  let t := (w.thin L q D).card
  let X := Fintype.card (K.Sample L)
  have h : (t:ℝ)*q^2 ≤ 27*(A.B:ℝ)^8*X*(loss q:ℝ)*D^3 := by
    have h' : t*q^2 ≤ 27*A.B^8*X*loss q*D^3 := by
      apply (w.thin_count hq dl D).trans
      unfold loss X
      exact le_of_eq (by ring)
    exact_mod_cast h'
  have p : 0 < (q:ℝ) := by positivity
  apply (mul_le_mul_iff_of_pos_right (pow_pos p 2)).mp
  calc
    _ = (t:ℝ)*q^2*(q:ℝ)^a := by ring
    _ ≤ 27*(A.B:ℝ)^8*X*(loss q:ℝ)*D^3*(q:ℝ)^a :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ 27*(A.B:ℝ)^8*X*(C*(q:ℝ)^ε)*((q:ℝ)^β)^3*(q:ℝ)^a := by
      gcongr
      · exact hC q hq
      exact cutoff_le β q
    _ = 27*C*(A.B:ℝ)^8*X*((q:ℝ)^ε*((q:ℝ)^β)^3*(q:ℝ)^a) := by ring
    _ = _ := by rw [exponent_identity e p,← mul_assoc _ ((q:ℝ)^(-2*ε)) _]

#print axioms loss_bound
#print axioms thin_bound

end Draw

end ThreeCubesResearch.QC
