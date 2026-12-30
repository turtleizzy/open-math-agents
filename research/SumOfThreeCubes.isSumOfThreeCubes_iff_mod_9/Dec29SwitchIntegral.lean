import Dec29SwitchBad

/-! At any noncube level a compatible family below exponent 693/500 has integral center. -/
namespace ThreeCubesResearch.Switch

open Stride FX.Mesh Seven RootBarrier XS

variable {n D : ℤ} {A : Vec} {E p a b : ℕ} {T : ℕ → Vec}

theorem common_prime (f : Fixed n D A E T) (d : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (s : Slow a b T) (rate : 500*a<193*b)
    (hp : p.Prime) (hd : (p:ℤ)∣D) (i : Fin 3) : (p:ℤ)∣A i := by
  by_contra w
  obtain ⟨C,N,h⟩ := s
  have t := f.turn i p hp.pos
  have bad : Bad D (RootBarrier.turn i A) (E*p) p :=
    ⟨hp,dvd_mul_left _ _,hd,by simpa [RootBarrier.turn] using w,no_zero t hn d⟩
  apply no_bad t bad (pinned t _ rate)
  exact ⟨C,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (h q e)⟩

#print axioms common_prime

theorem integral {D : ℤ} {A : Vec} {E : ℕ} (f : Fixed n D A E T) (d : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (s : Slow a b T) (rate : 500*a<193*b) :
    ∀ i, D∣A i := by
  by_cases unit : D.natAbs = 1
  · exact fun i => (Int.isUnit_iff.mpr (by simpa using Int.natAbs_eq_iff.mp unit)).dvd
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd unit
  have hd := Int.natCast_dvd.mpr dv
  obtain ⟨e,he⟩ := Int.natCast_dvd.mpr dv
  have hh : e≠0 := fun h => d (by rw [he,h,mul_zero])
  have g : ∀ i, ∃ u, A i=(p:ℤ)*u := common_prime f d hn s rate hp hd
  choose U hU using g
  have u := integral (f.divide hp.pos he hU) hh hn s rate
  intro i
  rw [he,hU]
  exact mul_dvd_mul_left _ (u i)
termination_by D.natAbs
decreasing_by
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  have := hp.one_lt
  have : 0< e.natAbs := Int.natAbs_pos.mpr hh
  nlinarith

theorem recover (f : Fixed n D A E T) (d : D≠0)
    (s : Slow a b T) (rate : 500*a<193*b) : Represented n := by
  by_cases h : ∃ y : ℤ, y^3=n
  · obtain ⟨y,e⟩ := h;exact ⟨y,0,0,by simpa using e⟩
  push Not at h
  obtain ⟨x,hx⟩ := integral f d h s rate 0
  obtain ⟨y,hy⟩ := integral f d h s rate 1
  obtain ⟨z,hz⟩ := integral f d h s rate 2
  refine ⟨x,y,z,mul_left_cancel₀ (pow_ne_zero 3 d) ?_⟩
  have e := f.level
  rw [cube,hx,hy,hz] at e
  linear_combination e

#print axioms integral
#print axioms recover

end ThreeCubesResearch.Switch
