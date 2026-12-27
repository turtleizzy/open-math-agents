import Dec27SixthSmall

/-! Exact local test on cube-free levels. -/
namespace ThreeCubesResearch.SixthPlane

variable {n m : ℤ} {p : ℕ} [Fact p.Prime]

def Free (n : ℤ) := ∀ p : ℕ, p.Prime → ¬(p:ℤ)^3 ∣ n
def Eligible (n : ℤ) := ¬4∣n ∧ (n:ZMod 9)≠0 ∧ (n:ZMod 9)≠4 ∧ (n:ZMod 9)≠5 ∧
    ∀ p : ℕ, p.Prime → 5≤p → (n:ZMod p)=0 → ∃ x : ZMod p, x^3=2

theorem exists_local (h : Eligible n) (m : ℤ) (p : ℕ) [Fact p.Prime] :
    Has ℤ_[p] n (U n m) (V n m) := by
  obtain ⟨h2,h0,h4,h5,h⟩ := h
  by_cases p2 : p=2
  · subst p;exact dyadic h2 _
  by_cases p3 : p=3
  · subst p;exact triadic h0 h4 h5 _
  have hp := (Fact.out : p.Prime)
  have hp5 : 5≤p := by
    have := hp.two_le
    by_contra! he
    interval_cases p <;> contradiction
  by_cases hn : (n:ZMod p)=0
  · exact multiple_level hp5 hn m (h p hp hp5 hn)
  exact unit_level hp5 hn m

theorem free_mod (h : Free n) (p : ℕ) [Fact p.Prime] : (n:ZMod (p^3)) ≠ 0 := by
  intro e
  have e' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  exact h p Fact.out (by simpa using e')

theorem mod_cube (e : Has ℤ_[p] n (U n m) (V n m)) (hp : (11340:ZMod p)=0) :
    ∃ a b : ZMod (p^3), (n:ZMod (p^3))=a^3-2*b^3 := by
  have d : (p:ℤ) ∣ 11340 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 11340 p).mp (by simpa using hp)
  have h : (p:ℤ)^3 ∣ parameter n m := by
    unfold parameter
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left d m) 3) _
  have hz : (parameter n m:ZMod (p^3))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h)
  obtain ⟨R,B,h⟩ := e
  let f := PadicInt.toZModPow (p:=p) 3
  refine ⟨f R,f B,?_⟩
  have e := congrArg f h.symm
  unfold form at e
  simp only [map_intCast,map_add,map_mul,map_ofNat,map_pow,map_sub] at e
  unfold U V den num at e
  push_cast at e
  rw [hz] at e
  linear_combination e

private theorem small2 : ∀ x y : ZMod 8,
    2*(x^3-2*y^3)=0 → x^3-2*y^3=0 := by decide

private theorem small3 : ∀ x y : ZMod 27,
    3*(x^3-2*y^3)=0 → x^3-2*y^3=0 := by decide +kernel

theorem necessary2 (h : Free n) (e : Has ℤ_[2] n (U n m) (V n m)) : ¬4∣n := by
  obtain ⟨x,y,hxy⟩ := mod_cube e (by decide)
  rintro ⟨k,hk⟩
  apply free_mod h 2
  rw [hxy]
  apply small2
  rw [←hxy,hk,Int.cast_mul,Int.cast_ofNat,←mul_assoc,show (2:ZMod 8)*4=0 by decide,zero_mul]

theorem necessary3 (h : Free n) (e : Has ℤ_[3] n (U n m) (V n m)) : (n:ZMod 9)≠0 := by
  obtain ⟨x,y,hxy⟩ := mod_cube e (by decide)
  intro hn
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  apply free_mod h 3
  rw [hxy]
  apply small3
  rw [←hxy,hk,Int.cast_mul,Int.cast_natCast,←mul_assoc,show (3:ZMod 27)*((9:ℕ):ZMod 27)=0 by decide,zero_mul]

end ThreeCubesResearch.SixthPlane
