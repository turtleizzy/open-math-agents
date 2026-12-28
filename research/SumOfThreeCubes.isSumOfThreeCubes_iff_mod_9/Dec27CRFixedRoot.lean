import Dec27CRFiberDense

/-! The algebraic lower bound against a rational anchor still holds
at a fixed second index. Accordingly the second exponent can be
chosen once per interval and arithmetic progression. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID

variable {n b : ℤ} {m R P Q : ℕ}

theorem root_fiber_apart (hn : ¬ ∃ y : ℤ, y^3=n) (hb : Bases P Q)
    (hm : 0<m) (hR : 0<R) : FiberApart P (rootSet n b m R P Q) := by
  rintro a ⟨d,hd,z,hz⟩ j C
  have hp : 1<(P:ℝ) := by exact_mod_cast hb.pgt
  have hq : 1<(Q:ℝ) := by exact_mod_cast hb.qgt
  have hr : 1≤(R:ℝ) := by exact_mod_cast hR
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let B := (d:ℝ)*m*R*Q^j*C
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (B^3+|(d:ℝ)^3*n|) hp
  refine ⟨N,?_⟩
  rintro i hi _ ⟨S,_,hs,rfl⟩
  have ht := cube_spacing hn hd hs (z*m)
  push_cast at ht
  have hlu : (P:ℝ)^N ≤ R*P^i*Q^j := by
    calc
      _ ≤ (P:ℝ)^i := pow_le_pow_right₀ hp.le hi
      _ ≤ R*(P:ℝ)^i := le_mul_of_one_le_left (by positivity) hr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq.le)
  by_contra! hs'
  have hscale := mul_le_mul_of_nonneg_left hs' (show 0≤(d:ℝ)*m*R*Q^j by positivity)
  have he : (d:ℝ)*m*R*Q^j*((P:ℝ)^i*|(S:ℝ)/(m*(R*P^i*Q^j))-a|) =
      |(d:ℝ)*S-z*m*(R*P^i*Q^j)| := by
    rw [←mul_assoc,←abs_of_nonneg (show 0≤(d:ℝ)*m*R*Q^j*P^i by positivity),
      ←abs_mul,←hz]
    congr 1
    field_simp
  rw [he] at hscale
  have hh := pow_le_pow_left₀ (abs_nonneg _) hscale 3
  unfold B at hN
  linarith only [hN,hlu,ht,hh]

theorem fixed_root_hits (h : RootsLive n b m R P Q) (hn : ¬ ∃ y : ℤ, y^3=n)
    (hb : Bases P Q) (hm : 0<m) (hR : 0<R) (N : ℕ) {u v : ℝ} (hu : u<v) :
    ∃ j ≥ N, ∀ M : ℕ, ∃ i ≥ M, ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧
      S^3 ≡ n [ZMOD (R:ℤ)*P^i*Q^j] ∧
      u < (S:ℝ)/(P^i*Q^j) ∧ (S:ℝ)/(P^i*Q^j) < v := by
  have hm' : 0<(m:ℝ)*R := by positivity
  obtain ⟨j,hj,hh⟩ := fiber_hits (h.tower hn hb hm hR) hb
    (root_fiber_apart hn hb hm hR) (div_lt_div_of_pos_right hu hm') N
  refine ⟨j,hj,?_⟩
  intro M
  obtain ⟨i,hi,_,⟨S,h1,h2,rfl⟩,hlo,hhi⟩ := hh M
  have he : (S:ℝ)/(m*(R*P^i*Q^j)) = (S:ℝ)/(P^i*Q^j)/(m*R) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he] at hlo hhi
  exact ⟨i,hi,S,h1,h2,(div_lt_div_iff_of_pos_right hm').mp hlo,
    (div_lt_div_iff_of_pos_right hm').mp hhi⟩

#print axioms fixed_root_hits
end ThreeCubesResearch.CR
