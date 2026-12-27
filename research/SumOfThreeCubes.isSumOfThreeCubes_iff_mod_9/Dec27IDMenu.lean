import Dec27IDMove
import Dec27IDDenProduct
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Infinitely many rational twist parameters for a given integral representation,
with a fixed common denominator whose cube is bounded by the absolute level. -/
namespace ThreeCubesResearch.ID.Twist.Inverse

def lifts (n x y z : ℤ) (d : ℕ) : Set ℚ :=
  {k | Image n x y z k 1 ∧ k ≠ 1 ∧ k.den ∣ d}

def limit (n x y z : ℤ) : ℕ := (width (base n (x+y+z)) (3*(x+y)*(y+z)^2)).natAbs

variable {n x y z : ℤ}

theorem infinite_lifts (he : x^3+y^3+z^3=n) (hn : n ≠ 0) (hs : n ≠ (x+y+z)^3)
    (hU : x+y ≠ 0) (hB : y+z ≠ 0) : (lifts n x y z (limit n x y z)).Infinite := by
  intro hf
  obtain ⟨t,hd,hv,hnot,J,hJ⟩ := move hn hs hU hB (hf.insert 1)
  let S := x+y+z
  let U := x+y
  let B := y+z
  let q := turn n S U B t
  have heq : (base n S:ℚ)*q = ((3*U*B^2:ℤ):ℚ)*J := by
    unfold q turn
    push_cast
    have hn' := (Int.cast_ne_zero (α:=ℚ)).mpr hn
    field_simp
    change (base n S:ℚ)*norm n S t=(n:ℚ)*J at hJ
    linear_combination (U:ℚ)*B^2*hJ
  have hden := Int.natAbs_dvd_natAbs.mpr (denominator_dvd (base_ne hn S) heq)
  rw [Int.natAbs_natCast] at hden
  have hi : Image n x y z q 1 := by
    dsimp only [q,S,U,B] at *
    push_cast at hd hv ⊢
    exact image hn hU hB he t hd hv
  have h1 : q ≠ 1 := fun h => hnot (Or.inl h)
  exact hnot (Or.inr ⟨hi,h1,hden⟩)

theorem limit_pos (hn : n ≠ 0) (x y z : ℤ) : 0 < limit n x y z :=
  Int.natAbs_pos.mpr (width_ne (base_ne hn (x+y+z)) _)

theorem limit_dvd (n x y z : ℤ) : limit n x y z ∣ n.natAbs := by
  unfold limit
  apply Int.natAbs_dvd_natAbs.mpr
  exact dvd_trans (show width (base n (x+y+z)) (3*(x+y)*(y+z)^2) ∣ base n (x+y+z) from
    ⟨_,by rw [mul_comm]; exact width_mul _ _⟩) (Int.gcd_dvd_left _ _)

theorem cyclic_product (he : x^3+y^3+z^3=n) (hn : n ≠ 0) :
    limit n x y z * limit n y z x * limit n z x y ∣ Int.gcd n ((x+y+z)^3) := by
  have hd : base n (x+y+z) ∣ 3*(x+y)*(y+z)*(z+x) := by
    rw [show 3*(x+y)*(y+z)*(z+x) = (x+y+z)^3-n by linear_combination -he]
    exact dvd_sub (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  have ht := Int.natAbs_dvd_natAbs.mpr (width_product (base_ne hn _) hd)
  rw [Int.natAbs_mul,Int.natAbs_mul] at ht
  unfold limit
  rw [show y+z+x=x+y+z by ring,show z+x+y=x+y+z by ring]
  unfold base at ht ⊢
  rw [Int.natAbs_natCast] at ht
  exact ht

theorem short_lift (he : x^3+y^3+z^3=n) (hnc : ∀ u : ℤ, u^3 ≠ n) :
    ∃ X Y Z : ℤ, ∃ d : ℕ, 0 < d ∧ d ∣ n.natAbs ∧ d^3 ≤ n.natAbs ∧
      (lifts n X Y Z d).Infinite := by
  have hn : n≠0 := by simpa using Ne.symm (hnc 0)
  have hU : x+y ≠ 0 := by
    intro h
    exact hnc z (by linear_combination he - (x^2-x*y+y^2)*h)
  have hB : y+z ≠ 0 := by
    intro h
    exact hnc x (by linear_combination he - (y^2-y*z+z^2)*h)
  have hC : z+x ≠ 0 := by
    intro h
    exact hnc y (by linear_combination he - (z^2-z*x+x^2)*h)
  have hd : base n (x+y+z) ∣ 3*(x+y)*(y+z)*(z+x) := by
    rw [show 3*(x+y)*(y+z)*(z+x) = (x+y+z)^3-n by linear_combination -he]
    exact dvd_sub (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  have hle : (base n (x+y+z)).natAbs ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left _ _))
  rcases short_width (base_ne hn _) hd with h|h|h
  · exact ⟨x,y,z,limit n x y z,limit_pos hn _ _ _,limit_dvd n _ _ _,h.trans hle,
      infinite_lifts he hn (hnc _).symm hU hB⟩
  · refine ⟨y,z,x,limit n y z x,limit_pos hn _ _ _,limit_dvd n _ _ _,?_,
      infinite_lifts (by linear_combination he) hn (hnc _).symm hB hC⟩
    unfold limit
    rw [show y+z+x=x+y+z by ring]
    exact h.trans hle
  · refine ⟨z,x,y,limit n z x y,limit_pos hn _ _ _,limit_dvd n _ _ _,?_,
      infinite_lifts (by linear_combination he) hn (hnc _).symm hC hU⟩
    unfold limit
    rw [show z+x+y=x+y+z by ring]
    exact h.trans hle

theorem bounded_lift (hnc : ∀ u : ℤ, u^3 ≠ n) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔
      ∃ x y z : ℤ, ∃ d : ℕ, 0 < d ∧ d ∣ n.natAbs ∧ d^3 ≤ n.natAbs ∧
        (lifts n x y z d).Infinite := by
  constructor
  · rintro ⟨x,y,z,h⟩
    exact short_lift h.symm hnc
  · rintro ⟨x,y,z,d,_,_,_,h⟩
    obtain ⟨k,hk,_,_⟩ := h.nonempty
    exact ⟨x,y,z,hk.level.symm⟩

#print axioms infinite_lifts
#print axioms cyclic_product
#print axioms short_lift
#print axioms bounded_lift

end ThreeCubesResearch.ID.Twist.Inverse
