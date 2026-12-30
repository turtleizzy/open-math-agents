import Dec30QCSwellNormalize

/-! All supported moduli on the same quadratic interval enjoy a subpower gradient lower bound. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def slope (S : Finset ℕ) := 2160*(100000000*mass S)

def OpenBand (T : ℕ → Vec) (S : Finset ℕ) (b : ℕ) :=
  ∀ q, Supported S q → 2^(3*b^2) ≤ q → q ≤ 2^(3*b^2+b) →
    ∀ v, v ≠ 0 → Seven.parallel q v (T q) → (q:ℤ)^2 < 2^(slope S*b)*sz v^3

theorem window (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (j : ℕ) :
    ∃ b, j ≤ b ∧ OpenBand T S b := by
  let P := 100000000*mass S
  let G := normG P
  have m := mass_pos f
  have p : 0 < P := by unfold P;positivity
  obtain ⟨k,l,w⟩ := wide row s no f (square_cost f) (max 2000 j)
  let b := center P k
  let B := G*(k+100)
  have kb : k ≤ b := (by omega : k ≤ 3*k+209).trans (Nat.le_mul_of_pos_left _ p)
  refine ⟨b,by omega,?_⟩
  intro q y low high v nz z
  have u : 2^((3*k+116)*B) ≤ q := (Nat.pow_le_pow_right (by decide) (center_low P k)).trans low
  have h : q ≤ 2^((3*k+120)*B) := high.trans
    (Nat.pow_le_pow_right (by decide) (center_high p (by omega)))
  have t : (2:ℤ)^(2*k*B) < sz v := w _ y u h _ nz z
  have val : (q:ℤ) ≤ (2:ℤ)^((3*k+120)*B) := by exact_mod_cast h
  have gap : 240*B ≤ slope S*b := center_loss P k
  apply (pow_le_pow_left₀ (by positivity) val 2).trans_lt
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ t (by positivity) (by decide : (3:ℕ) ≠ 0)) (by positivity : (0:ℤ) < 2^(slope S*b)))
  rw [← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by nlinarith only [gap])

theorem criterion (row : Row n T) (s : Slow 1 3 T) (f : Active T S)
    (obs : ∀ᶠ b in atTop, ∃ q, Supported S q ∧ 2^(3*b^2) ≤ q ∧ q ≤ 2^(3*b^2+b) ∧
      ∃ v, v ≠ 0 ∧ Seven.parallel q v (T q) ∧ 2^(slope S*b)*sz v^3 ≤ (q:ℤ)^2) :
    IsSumOfThreeCubes n := by
  by_contra no
  obtain ⟨i,h⟩ := eventually_atTop.1 obs
  obtain ⟨b,l,w⟩ := window row s no f i
  obtain ⟨q,y,t,u,v,z,g,d⟩ := h b l
  exact (w q y t u v z g).not_ge d

#print axioms window
#print axioms criterion
end
end Swell

end ThreeCubesResearch.QC
