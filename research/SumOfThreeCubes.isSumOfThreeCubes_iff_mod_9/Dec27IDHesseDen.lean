import Dec27IDTotalDen

/-! Median of three divisibilities, with different scaling in every complementary pair.
This includes coprime composite switches supported on any of the three coordinates. -/
namespace ThreeCubesResearch.ID.TotalDen

open RyleySquareDenominator

private theorem single_int (q : ℚ) (m : ℤ) :
    q.den ∣ m.natAbs ↔ ∃ a : ℤ, (m:ℚ)*q=a := by
  rw [←Int.natAbs_natCast q.den,Int.natAbs_dvd_natAbs]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨q.num*k,by push_cast; rw [mul_right_comm,Rat.den_mul_eq_num]⟩
  · rintro ⟨a,ha⟩
    by_cases hm : m=0
    · simp [hm]
    have he : Rat.divInt a m = q := by
      rw [Rat.divInt_eq_div,div_eq_iff (by exact_mod_cast hm : (m:ℚ)≠0),←ha,mul_comm]
    simpa only [he] using Rat.den_dvd a m

private theorem scale_pair {m r k : ℤ} {u v : ℚ}
    (h : (m:ℚ)*u=r*v) : u.den∣m.natAbs*k.natAbs ↔ v.den∣r.natAbs*k.natAbs := by
  rw [←Int.natAbs_mul,←Int.natAbs_mul,single_int,single_int]
  push_cast
  rw [mul_right_comm,mul_right_comm (r:ℚ),h]

private theorem combine {a b k d : ℕ} (h : a.Coprime b)
    (ha : d∣a*k) (hb : d∣b*k) : d∣k := by
  simpa [Nat.gcd_mul_right,h.gcd_eq_one] using Nat.dvd_gcd ha hb

private theorem three_way {a b c k d : ℕ} (hab : a.Coprime b)
    (hbc : b.Coprime c) (hca : c.Coprime a)
    (ha : d∣a*b*k) (hb : d∣b*c*k) (hc : d∣c*a*k) : d∣k := by
  have h1 : d∣b*k := combine hca (by rw [←mul_assoc,mul_comm c b]; exact hb)
    (by rw [←mul_assoc]; exact ha)
  have h2 : d∣c*k := combine hab (by rw [←mul_assoc,mul_comm a c]; exact hc)
    (by rw [←mul_assoc]; exact hb)
  exact combine hbc h1 h2

private theorem den_pair {x y z : ℚ} {n : ℤ} (he : x^3+y^3+z^3=n) (m : ℕ) :
    commonDen x y z∣m ↔
      (y+z).den∣m ∧ (x+z).den∣m ∧ (x+y).den∣m := by
  rw [two_lcm he,Nat.lcm_dvd_iff]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have h' : commonDen x y z ∣ m := by rw [two_lcm he,Nat.lcm_dvd_iff]; exact h
  obtain ⟨a,b,_,ha,hb,_⟩ := (denominator _ _ _ _).mp h'
  exact (single _ _).mpr ⟨a+b,by push_cast at *; linear_combination ha+hb⟩

private theorem den_join {x y z : ℚ} {n : ℤ} {a b k : ℕ} (he : x^3+y^3+z^3=n)
    (ha : (y+z).den∣a*k) (hb : (x+z).den∣b*k) : commonDen x y z∣a*b*k := by
  rw [two_lcm he,Nat.lcm_dvd_iff]
  exact ⟨dvd_trans ha (by rw [mul_right_comm]; exact dvd_mul_right _ _),
    dvd_trans hb (by rw [mul_assoc]; exact dvd_mul_left _ _)⟩

theorem scaled_denominator {x y z u v w : ℚ} {n m a b c : ℤ}
    (he : x^3+y^3+z^3=n) (hf : u^3+v^3+w^3=n)
    (h1 : (m:ℚ)*(y+z)=a*(v+w)) (h2 : (m:ℚ)*(x+z)=b*(u+w))
    (h3 : (m:ℚ)*(x+y)=c*(u+v)) (hab : a.natAbs.Coprime b.natAbs)
    (hbc : b.natAbs.Coprime c.natAbs) (hca : c.natAbs.Coprime a.natAbs) :
    commonDen u v w = commonDen x y z / (commonDen x y z).gcd m.natAbs := by
  have hm : 0 < commonDen x y z :=
    Nat.lcm_pos x.den_pos (Nat.lcm_pos y.den_pos z.den_pos)
  have hi (k : ℕ) : commonDen u v w∣k ↔
      commonDen x y z / (commonDen x y z).gcd m.natAbs∣k := by
    have e1 := scale_pair (k:=(k:ℤ)) h1
    have e2 := scale_pair (k:=(k:ℤ)) h2
    have e3 := scale_pair (k:=(k:ℤ)) h3
    simp only [Int.natAbs_natCast] at e1 e2 e3
    rw [gcd_clear _ _ _ hm,den_pair he,e1,e2,e3]
    constructor
    · intro h
      obtain ⟨h1',h2',h3'⟩ := (den_pair hf _).mp h
      exact ⟨dvd_trans h1' (dvd_mul_left _ _),dvd_trans h2' (dvd_mul_left _ _),
        dvd_trans h3' (dvd_mul_left _ _)⟩
    · rintro ⟨ha,hb,hc⟩
      apply three_way hab hbc hca
      · exact den_join hf ha hb
      · have e : v^3+w^3+u^3=n := by linear_combination hf
        rw [add_comm u w] at hb
        rw [add_comm u v] at hc
        simpa only [commonDen,Nat.lcm_dvd_iff,and_assoc,and_comm,and_left_comm] using den_join e hb hc
      · have e : w^3+u^3+v^3=n := by linear_combination hf
        rw [add_comm v w] at ha
        simpa only [commonDen,Nat.lcm_dvd_iff,and_assoc,and_comm,and_left_comm] using den_join e hc ha
  exact Nat.dvd_antisymm ((hi _).mpr dvd_rfl) ((hi _).mp dvd_rfl)

#print axioms scaled_denominator
end ThreeCubesResearch.ID.TotalDen
