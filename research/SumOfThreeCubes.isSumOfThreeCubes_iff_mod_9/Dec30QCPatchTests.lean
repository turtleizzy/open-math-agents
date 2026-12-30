import Dec30QCPatchDivisor

/-! Finite congruence tests for a rational approximation to a compatible row. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

variable {Y M H m : ℕ}

def Tests (T : ℕ → Vec) (D : ℤ) (A : Vec) (d H : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ H → ∀ i, (m:ℤ) ∣ (d:ℤ)*(A i-D*T m i)

theorem Tests.mult (u : Tests T D A d H) (f : Row n T)
    (hm : 0 < m) (mH : m ≤ H) (hq : 0 < q) (a : m ∣ q) (i) :
    (m:ℤ) ∣ (d:ℤ)*(A i-D*T q i) := by
  rw [show (d:ℤ)*(A i-D*T q i)=(d:ℤ)*(A i-D*T m i)-(d:ℤ)*D*(T q i-T m i) by ring]
  exact dvd_sub (u m hm mH i) (dvd_mul_of_dvd_right (f.compatible m q hm hq a i) _)

def Supply (d H M : ℕ) : Prop := M ∣ Nat.lcmUpto H ∧ M.Coprime d

theorem Supply.small (a : Supply d H M) (l : g ∣ M) : Supply d H g :=
  ⟨l.trans a.1,a.2.of_dvd_left l⟩

theorem Supply.pos (a : Supply d H M) : 0 < M :=
  Nat.pos_of_dvd_of_pos a.1 (Nat.lcmUpto_pos _)

theorem supply (hd : 0 < d) (y : Y ≤ H) : Supply d H (free d (Nat.lcmUpto Y)) := by
  refine ⟨(free_dvd _ _).trans ?_,free_coprime hd (Nat.lcmUpto_pos _)⟩
  apply Finset.lcm_dvd_iff.mpr
  intro m v
  have w := Finset.mem_Icc.mp v
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨w.1,w.2.trans y⟩)

theorem Chosen.pg (c : Chosen d Z r g) : 0 < g := Nat.pos_of_dvd_of_pos c.div c.pos

theorem Supply.grow (a : Supply d H G₀) (c : Chosen (d*G₀) Z r g) (le : Z^95 ≤ H) :
    Supply d H (G₀*g) := by
  have w := (Nat.le_of_dvd c.pos c.div).trans (c.bound.trans le)
  have b : g ∣ Nat.lcmUpto H :=
    Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨c.pg,w⟩)
  exact ⟨(c.cop.of_dvd_right (dvd_mul_left G₀ d)).symm.mul_dvd_of_dvd_of_dvd a.1 b,
    a.2.mul_left (c.cop.of_dvd_right (dvd_mul_right d G₀))⟩

theorem Tests.cover (u : Tests T D A d H) (f : Row n T) (hy : 0 < H)
    (s : Supply d H M) (hq : 0 < q) (a : M ∣ q) (i) : (M:ℤ) ∣ A i-D*T q i := by
  have cop : IsCoprime (M:ℤ) (d:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using s.2)
  apply cop.dvd_of_dvd_mul_left
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp w
  rw [← Int.natCast_dvd]
  exact u.mult f (pow_pos hp.pos k) (prime_cap hp hy (w.trans s.1)) hq (w.trans a) i

#print axioms Tests.cover
#print axioms Supply.grow

end
end Patch

end ThreeCubesResearch.QC
