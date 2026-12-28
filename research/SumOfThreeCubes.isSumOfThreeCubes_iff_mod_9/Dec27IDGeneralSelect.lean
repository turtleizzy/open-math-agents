import Dec27IDGeneralGrowth

/-! Simultaneous congruences and unbounded multipliers. -/
namespace ThreeCubesResearch.ID.Translate

theorem select {c : ℤ} (hc : c%3=1) (N : ℕ) :
    ∃ a G B D r v K J s : ℤ, Seed c a G B D r v K J s ∧ (N:ℤ)< |K| := by
  have hc₀ : c≠0 := by omega
  have hc₁ : 1≤c^2 := by have h := sq_pos_of_ne_zero hc₀;omega
  obtain ⟨z,hz⟩ : 3∣c-1 := by omega
  obtain ⟨b,hb⟩ : 3∣c^2-1 := by
    exact ⟨z*(c+1),by linear_combination (c+1)*hz⟩
  have hb₀ : 0≤b := by omega
  let a := c^3
  let G := 1+128*a^2
  let J := 1+64*a^2
  let M := (N:ℤ)+5*G+8* |a|+1
  let t := 10*b+c^2*M
  let s := G*(J*t-8*a)
  let r := 1+8*a*s
  let v := -s+4*a*(2-s^2)
  let D := 8*a*v
  let B := G-D
  let K := 7*B^3+2*v*(3*B^2-(G+1)*D^2)
  have hG : 1≤G := by unfold G;nlinarith [sq_nonneg a]
  have hJ : 1≤J := by unfold J;nlinarith [sq_nonneg a]
  have hM : 0≤M := by unfold M;positivity
  have ht : M≤t := by
    have he := le_mul_of_one_le_left hM hc₁
    unfold t
    omega
  have ht₀ : M≤J*t := ht.trans (le_mul_of_one_le_left (by omega) hJ)
  have hs : (N:ℤ)+5*G< s := by
    have hma := le_abs_self a
    have hl : (N:ℤ)+5*G<J*t-8*a := by unfold M at ht₀;omega
    exact hl.trans_le (le_mul_of_one_le_left (by omega) hG)
  have hJ' : J∣s-8*a := by
    refine ⟨G*t-16*a,?_⟩
    unfold s G J
    ring
  have hC : c∣3*s+10 := by
    let g := 128*a*(J*t-8*a)+64*a*t-8
    have he : s=t+a*g := by unfold s g G J;ring
    refine ⟨10*c+3*c*M+3*c^2*g,?_⟩
    rw [he]
    unfold t
    have ha : a=c^3 := rfl
    linear_combination -10*hb + 3*g*ha
  have hf : Frame c a G B D r v K :=
    ⟨rfl,rfl,by unfold B;ring,by unfold B D r v G;ring,rfl,rfl⟩
  have h : Seed c a G B D r v K J s :=
    ⟨hf,hc,by unfold G J;ring,rfl,rfl,dvd_mul_right ..,hJ',hC⟩
  exact ⟨a,G,B,D,r,v,K,J,s,h,lt_of_lt_of_le (by omega : (N:ℤ)< s)
    (h.growth (by omega) (by omega))⟩

#print axioms select

end ThreeCubesResearch.ID.Translate
