import Mathlib

/-! An integer interval and a congruence determine a coordinate. A second partition records spacing. -/
namespace ThreeCubesResearch.DyadicCount

variable {C J i j b N : ℕ} {x y : ℤ}

def bucket (b N : ℕ) (x : ℤ) := (x/b+(N:ℤ)).toNat

theorem low (p : 0< b) (v : |x|≤(N:ℤ)*(b:ℤ)) : 0≤ x/b+(N:ℤ) := by
  have h : -(N:ℤ)≤ x/b := by
    rw [Int.le_ediv_iff_mul_le (by positivity : 0<(b:ℤ)),neg_mul]
    exact (abs_le.mp v).1
  omega

theorem bucket_size (p : 0< b) (v : |x|≤(N:ℤ)*(b:ℤ)) : bucket b N x < 2*N+1 := by
  have h : x/b < (N:ℤ)+1 := by
    rw [Int.ediv_lt_iff_lt_mul (by positivity : 0<(b:ℤ)),add_mul,one_mul]
    exact (abs_le.mp v).2.trans_lt (lt_add_of_pos_right _ (by positivity))
  unfold bucket
  omega

theorem bucket_inj (p : 0< b) (v : |x|≤(N:ℤ)*(b:ℤ)) (w : |y|≤(N:ℤ)*(b:ℤ))
    (d : x ≡ y [ZMOD b]) (e : bucket b N x=bucket b N y) : x=y := by
  have l := low p v
  have r := low p w
  unfold bucket at e
  have f : x/b=y/b := by omega
  have g := Int.emod_add_mul_ediv x b
  change x%b=y%b at d
  rw [d,f,Int.emod_add_mul_ediv] at g
  exact g.symm

def slot (C J m i : ℕ) := C*(i-J)/m

theorem slot_size {m : ℕ} (p : 0< m) (h : i< J+m) : slot C J m i< C+1 := by
  unfold slot
  rw [Nat.div_lt_iff_lt_mul p,add_mul,one_mul]
  exact (Nat.mul_le_mul_left C (show i-J≤ m by omega)).trans_lt (Nat.lt_add_of_pos_right p)

theorem slot_gap {m : ℕ} (p : 0< m) (h : J≤ i) (k : i< j)
    (v : slot C J m i=slot C J m j) : C*(j-i)< m := by
  unfold slot at v
  have u := Nat.mod_add_div (C*(i-J)) m
  have w := Nat.mod_add_div (C*(j-J)) m
  have e := Nat.mod_lt (C*(j-J)) p
  rw [v] at u
  rw [show j-i=(j-J)-(i-J) by omega,Nat.mul_sub]
  omega

#print axioms bucket_inj
#print axioms slot_gap

end ThreeCubesResearch.DyadicCount
