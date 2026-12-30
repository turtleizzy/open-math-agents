import Dec30QCPatchWave

/-! Every short vector in the strip carries its affine observation to all small test moduli. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec}

set_option exponentiation.threshold 160000 in
theorem Wave.signal (e : Wave T h q u) (b : Window n T h) :
    Signal T ((((h^2)^4)^200)^95) (((2:ℤ)^(h^3))^8) u (dot u (T q)) := by
  obtain ⟨x,y⟩ := e.height b
  refine ⟨x,y,fun m pm hm => ?_⟩
  have gr (j : ℕ) (a : h < j) : sz (T j)^3 ≤ (↑(h^51000:ℕ):ℤ)*j^4 := by
    apply (b.growth j a).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Nat.cast_pow]
    exact le_self_pow₀ b.one (by decide)
  have z : m ≤ (h^51000)^3 := by
    apply hm.trans
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right b.hp (by decide)
  have t := (e.brief b).freeze b.row e.low gr e.line pm z
  have pq := Nat.zero_lt_of_lt e.low
  rw [← t]
  exact FX.Mesh.congr.pairing (b.row.compatible m (q*m) pm (mul_pos pq pm) (dvd_mul_left _ _)) u

theorem Window.allowance (b : Window n T h) :
    6*(((2:ℤ)^(h^3))^8)^3 ≤ (↑(2^((h^2)^2):ℕ):ℤ) := by
  have hl : 100000 ≤ h := b.big
  have y : 3+(h^3*(8*3)) ≤ (h^2)^2 := by
    have v := Nat.mul_le_mul_left (h^3) hl
    have w := pow_pos b.hp 3
    nlinarith only [v,w]
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) y
  rw [pow_add,pow_mul, pow_mul _ 8 3] at t
  exact_mod_cast (Nat.mul_le_mul_right _ (show (6:ℕ) ≤ 2^3 by decide)).trans t

theorem Window.widen (b : Window n T h) :
    ∀ q : ℕ, 2^((h^2)^2) < q → sz (T q)^3 ≤ (↑((h^2)^4:ℕ):ℤ)*q^4 := by
  intro q hq
  have u : h ≤ 2^((h^2)^2) :=
    (show h ≤ (h^2)^2 by
      rw [← pow_mul];exact le_self_pow₀ b.hp (by decide)).trans (Nat.lt_two_pow_self.le)
  apply (b.growth q (u.trans_lt hq)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← pow_mul,Nat.cast_pow]
  exact le_self_pow₀ b.one (by decide)

#print axioms Wave.signal
#print axioms Window.allowance
#print axioms Window.widen

end
end Patch

end ThreeCubesResearch.QC
