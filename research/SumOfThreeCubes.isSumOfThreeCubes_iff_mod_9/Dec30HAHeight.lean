import Dec30HACount

/-! The common height constant can depend just on the prefix, independently of the tested moduli and exponent. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

variable {f : ℕ → Anchor n} {S I : Finset ℕ}

def cap (f : ℕ → Anchor n) (I : Finset ℕ) : ℤ :=
  1 + ∑ i ∈ I,(f i).C

theorem cap_pos (f : ℕ → Anchor n) (I : Finset ℕ) : 0 < cap f I :=
  add_pos_of_pos_of_nonneg (by decide) (sum_nonneg fun j _ => (f j).family.pos.le)

theorem le_cap (f : ℕ → Anchor n) (i : ℕ) (u : i ∈ I) : (f i).C ≤ cap f I := by
  have l := single_le_sum (f:=fun j => (f j).C) (fun j _ => (f j).family.pos.le) u
  unfold cap
  omega

def Short (C : ℤ) (T : ℕ → Vec) (m r q : ℕ) :=
  sz (T q)^(2*m) ≤ C^(2*m)*(q:ℤ)^(2*m+r)

theorem Anchor.height (x : Anchor n) (h : x.C ≤ C) (v : Fits x.D m r q) :
    Short C x.points m r q := by
  have u := x.family.pos.trans_le h
  have b : (↑(part x.D q).sqrt:ℤ)^(2*m) ≤ (q:ℤ)^r := by
    exact_mod_cast (show (part x.D q).sqrt^(2*m) ≤ q^r from by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) m).trans v.2)
  have s := family_estimate x.family v.1
  have l : sz (x.points q) ≤ C*q*(part x.D q).sqrt := by
    apply s.trans
    gcongr
  unfold Short
  apply (pow_le_pow_left₀ (sz_nonneg _) l (2*m)).trans
  rw [mul_pow,mul_pow,pow_add (q:ℤ),← mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)

theorem Anchor.linear (x : Anchor n) (h : x.C ≤ C)
    (p : 0 < q) (v : x.D.natAbs.Coprime q) : sz (x.points q) ≤ C*q := by
  have e : IsCoprime x.D (q:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using v
  have y := x.family.bound e p Nat.one_pos
  simp only [Nat.sqrt_one,Nat.cast_one,mul_one] at y
  exact (FX.Mesh.bound y).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem Anchor.large_set (x : Anchor n) (h : x.C ≤ C) (v : ∀ a ∈ S,Fits x.D m r a)
    (s : q ∈ Submonoid.closure (S : Set ℕ)) (u : 0 < b) (p : x.D.natAbs.Coprime b) :
    Short C x.points m r (q*b) :=
  x.height h ((fits_closure v s).mul (fits_of_coprime p u m r))

#print axioms Anchor.height
#print axioms Anchor.linear
#print axioms Anchor.large_set

end
end ThreeCubesResearch.HA
