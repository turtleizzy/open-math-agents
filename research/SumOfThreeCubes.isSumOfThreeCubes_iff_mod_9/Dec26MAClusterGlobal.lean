import Dec26MAClusterLift

/-! Arbitrarily large integral parameters on the Hesse side at every nonzero
level. The last theorem gives the two-cube return modulo nine. -/
namespace ThreeCubesResearch.Cluster

variable {n P Q v Z d : ℤ}

theorem lower (hn : n≠0) (hp : 2≤P) (hl : 2*P≤|v|)
    (hq : Q=(n^2)^2*v^3-P^3) :
    8≤|Q| ∧ |n| * |v|^3≤2* |Q| := by
  have hu : 1≤|n| := by have := abs_pos.mpr hn;omega
  have hv : 4≤|v| := by omega
  have hb : (|n|^2)^2* |v|^3-P^3≤|Q| := by
    have hx := abs_sub_abs_le_abs_sub ((n^2)^2*v^3) (P^3)
    rw [abs_mul,abs_pow,abs_pow,abs_pow,abs_pow,abs_of_nonneg (show 0≤P by omega),←hq] at hx
    exact hx
  have h4 : |n|≤(|n|^2)^2 := by nlinarith [sq_nonneg (|n|^2-1)]
  have h1 := mul_le_mul_of_nonneg_right h4 (show 0≤|v|^3 by positivity)
  have h2 := le_mul_of_one_le_left (show 0≤|v|^3 by positivity) hu
  have h3 := pow_le_pow_left₀ (show 0≤2*P by omega) hl 3
  have h5 := pow_le_pow_left₀ (show (0:ℤ)≤4 by decide) hv 3
  constructor <;> nlinarith only [hb,h1,h2,h3,h5]

theorem size (hn : n≠0) (hp : 2≤P) (hl : 2*P≤|v|)
    (hq : Q=(n^2)^2*v^3-P^3) (he : 3*Z*P*(n*v)=1-Q^2) : |v|< |Z| := by
  obtain ⟨h8,h2⟩ := lower hn hp hl hq
  have hb : 6* |Q|< |Q|^2-1 := by nlinarith
  have hf : 1-Q^2≤0 := by rw [←sq_abs];nlinarith
  have hh := congrArg abs he
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show (0:ℤ)≤3 by decide),
    abs_of_nonneg (show 0≤P by omega),abs_of_nonpos hf,←sq_abs] at hh
  by_contra! ht
  have h0 := mul_le_mul ht (show P≤|v| by omega) (by omega) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0≤|n| * |v| by positivity)
  nlinarith only [h2,hb,hh,h1]

theorem arbitrarily_large (n : ℤ) (hn : n≠0) (k : ℕ) :
    ∃ P Q d Z : ℤ, k< |Z| ∧ Point n P Q d Z := by
  obtain ⟨P,V,b,hk,h⟩ := unbounded rfl hn k
  obtain ⟨v,c,hv,ho⟩ := orient h
  have hl : 2*P≤|v| := by rw [hv];exact h.le
  have hs := h.pos
  obtain ⟨Z,he,hp⟩ := realize rfl hn (show v≠0 by intro hz;rw [hz,abs_zero] at hl;omega) ho rfl
  exact ⟨_,_,_,_,by have := size hn hs hl rfl he;omega,hp⟩

theorem local_pair (h : Point n P Q d Z) (ha : ¬9∣n-4) (hb : ¬9∣n+4) :
    ∃ x y : ℤ, 9∣n-Z^3-(x^3+y^3) := by
  have h0 : 3∣Z → 9∣Z^3 := by
    rintro ⟨k,hk⟩
    exact ⟨3*k^3,by rw [hk];ring⟩
  have h1 : 3∣Z-1 → 9∣Z^3-1 := by
    rintro ⟨k,hk⟩
    exact ⟨3*k^3+3*k^2+k,by rw [show Z=3*k+1 by omega];ring⟩
  have h2 : 3∣Z+1 → 9∣Z^3+1 := by
    rintro ⟨k,hk⟩
    exact ⟨3*k^3-3*k^2+k,by rw [show Z=3*k-1 by omega];ring⟩
  have hx := h.unit
  have hy := h.zero
  have hr : 9∣n-Z^3 ∨ 9∣n-Z^3-1 ∨ 9∣n-Z^3+1 ∨ 9∣n-Z^3-2 ∨ 9∣n-Z^3+2 := by omega
  rcases hr with a|a|a|a|a
  · exact ⟨0,0,by simpa using a⟩
  · exact ⟨1,0,by simpa using a⟩
  · exact ⟨-1,0,by norm_num;omega⟩
  · exact ⟨1,1,by norm_num;omega⟩
  · exact ⟨-1,-1,by norm_num;omega⟩

#print axioms lower
#print axioms size
#print axioms arbitrarily_large
#print axioms local_pair
end ThreeCubesResearch.Cluster
