import Dec27IDDense

/-! The needed separation from every rational number follows from
the nonzero integer cube difference, which is a multiple of the
modulus. No Diophantine approximation estimate is used. -/

namespace ThreeCubesResearch.ID
variable {n S D : ℤ} {P Q m R d : ℕ}

theorem noncube_difference (hn : ¬ ∃ y : ℤ, y^3=n) (hd : 0<d) (x : ℤ) :
    x^3 ≠ (d:ℤ)^3*n := by
  intro hx
  have hd' := (Int.pow_dvd_pow_iff (a:=(d:ℤ)) (b:=x) (by decide : 3 ≠ 0)).mp ⟨n,hx⟩
  obtain ⟨y,hy⟩ := hd'
  rw [hy,mul_pow] at hx
  exact hn ⟨y,mul_left_cancel₀ (by positivity) hx⟩

theorem cube_spacing (hn : ¬ ∃ y : ℤ, y^3=n) (hd : 0<d)
    (hs : S^3 ≡ n [ZMOD D]) (z : ℤ) :
    (D:ℝ) ≤ |(d:ℝ)*S-z*D|^3 + |(d:ℝ)^3*n| := by
  let x := (d:ℤ)*S-z*D
  have he : x ≡ (d:ℤ)*S [ZMOD D] :=
    Int.modEq_iff_dvd.mpr ⟨z,by unfold x;ring⟩
  have he' : x^3 ≡ (d:ℤ)^3*n [ZMOD D] := by
    have hi := he.pow 3
    rw [mul_pow] at hi
    exact hi.trans (hs.mul_left _)
  have hd' := he'.symm.dvd
  have hne : 0 < |x^3-(d:ℤ)^3*n| :=
    abs_pos.mpr (sub_ne_zero.mpr (noncube_difference hn hd x))
  have ht := Int.le_of_dvd hne (show D ∣ |x^3-(d:ℤ)^3*n| by simpa using hd')
  have hu := ht.trans (abs_sub _ _)
  rw [abs_pow] at hu
  unfold x at hu
  exact_mod_cast hu

theorem cubic_apart (hn : ¬ ∃ y : ℤ, y^3=n) (hb : Bases P Q)
    (hm : 0<m) (hR : 0<R) {a : ℝ} (ha : Torsion a) (C : ℝ) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → ∀ S : ℤ,
      S^3 ≡ n [ZMOD (R:ℤ)*P^i*Q^j] →
        C < (P:ℝ)^i*Q^j*|(S:ℝ)/(m*(R*P^i*Q^j))-a| := by
  obtain ⟨d,hd,z,hz⟩ := ha
  have hp : 1<(P:ℝ) := by exact_mod_cast hb.pgt
  have hq : 1<(Q:ℝ) := by exact_mod_cast hb.qgt
  have hr : 1≤(R:ℝ) := by exact_mod_cast hR
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let B := (d:ℝ)*m*R*C
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (B^3+|(d:ℝ)^3*n|) hp
  refine ⟨N,?_⟩
  intro i j hi hj S hs
  have ht := cube_spacing hn hd hs (z*m)
  push_cast at ht
  have hlu : (P:ℝ)^N ≤ R*P^i*Q^j := by
    calc
      _ ≤ (P:ℝ)^i := pow_le_pow_right₀ hp.le hi
      _ ≤ R*(P:ℝ)^i := le_mul_of_one_le_left (by positivity) hr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq.le)
  by_contra! hs'
  have hscale := mul_le_mul_of_nonneg_left hs' (show 0≤(d:ℝ)*m*R by positivity)
  have he : (d:ℝ)*m*R*((P:ℝ)^i*Q^j*|(S:ℝ)/(m*(R*P^i*Q^j))-a|) =
      |(d:ℝ)*S-z*m*(R*P^i*Q^j)| := by
    rw [←mul_assoc,←abs_of_nonneg (show 0≤(d:ℝ)*m*R*((P:ℝ)^i*Q^j) by positivity),
      ←abs_mul,←hz]
    congr 1
    field_simp
  rw [he] at hscale
  have hh := pow_le_pow_left₀ (abs_nonneg _) hscale 3
  unfold B at hN
  linarith only [hN,hlu,ht,hh]

#print axioms cubic_apart
end ThreeCubesResearch.ID
