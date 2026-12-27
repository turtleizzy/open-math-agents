import Dec27Turn187

/-! A dyadic criterion for infinitely many distinct rational pairs of cubes. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn

variable {d X Y Z : ℤ}

def Seed (d X Y Z : ℤ) : Prop :=
  X^3+Y^3=d*Z^3 ∧ Odd X ∧ Odd Y ∧ Z≠0 ∧ 2∣Z

private theorem advance (h : Seed d X Y Z) :
    ∃ A B C : ℤ, Seed d A B C ∧ 2*Z∣C := by
  obtain ⟨hxy,hx,hy,hz,he⟩ := h
  have ha := Int.odd_iff.mp (hx.pow (n:=3))
  have hb := Int.odd_iff.mp (hy.pow (n:=3))
  have hn : X^3-Y^3≠0 := by
    intro h
    have h8 : 2^3∣X^3+Y^3 := hxy.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 3) d
    omega
  have hd : 2∣X^3-Y^3 := by omega
  refine ⟨X*(X^3+2*Y^3),-(Y*(2*X^3+Y^3)),Z*(X^3-Y^3),
    ⟨?_,hx.mul (Int.odd_iff.mpr (by omega)),?_,mul_ne_zero hz hn,dvd_mul_of_dvd_left he _⟩,?_⟩
  · linear_combination (X^3-Y^3)^3*hxy
  · have h1 := hy.mul (show Odd (2*X^3+Y^3) by rw [Int.odd_iff];omega)
    rw [Int.odd_iff] at h1 ⊢
    omega
  · rw [mul_comm 2]
    exact mul_dvd_mul_left Z hd

theorem dyadic (h : Seed d X Y Z) (k : ℕ) :
    ∃ A B C : ℤ, Seed d A B C ∧ 2^k∣C := by
  induction k with
  | zero => exact ⟨X,Y,Z,h,by simp⟩
  | succ k ih =>
    obtain ⟨x,y,z,h1,h2⟩ := ih
    obtain ⟨a,b,c,hc,hd⟩ := advance h1
    exact ⟨a,b,c,hc,by rw [pow_succ'];exact dvd_trans (mul_dvd_mul_left 2 h2) hd⟩

def PairSet (d : ℤ) := {x : ℚ | ∃ y : ℚ, x^3+y^3=d}

theorem infinite_pairs (h : Seed d X Y Z) : (PairSet d).Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (Set.Finite.image Rat.den hf).bddAbove
  obtain ⟨a,b,c,⟨e,ha,_,hc,_⟩,hd⟩ := dyadic h B
  let x := (a:ℚ)/c
  have nc : (c:ℚ)≠0 := Int.cast_ne_zero.mpr hc
  have xpos : x∈PairSet d := by
    refine ⟨(b:ℚ)/c,?_⟩
    unfold x
    field_simp
    rw [mul_comm d] at e
    exact_mod_cast e
  have le : x.den≤B := hB (Set.mem_image_of_mem _ xpos)
  have ex : a*(x.den:ℤ)=c*x.num := by
    have hq : (a:ℚ)*(x.den:ℚ)=c*(x.num:ℚ) := by
      rw [←Rat.den_mul_eq_num]
      unfold x
      field_simp
    exact_mod_cast hq
  have cp := Int.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣a by have := Int.odd_iff.mp ha;omega)
  have dv : (2:ℤ)^B∣(x.den:ℤ) :=
    cp.pow_left.dvd_of_dvd_mul_left (by rw [ex];exact dvd_mul_of_dvd_left hd _)
  have dv' : (2:ℕ)^B∣x.den := by exact_mod_cast dv
  exact Nat.not_lt_of_le ((Nat.le_of_dvd x.den_pos dv').trans le) Nat.lt_two_pow_self

#print axioms infinite_pairs
end ThreeCubesResearch.ReciprocalPlane.Turn
