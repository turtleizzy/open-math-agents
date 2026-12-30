import Dec30QCPatchRadius

/-! At each complete block every small nonnegative residue has a representative. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Finset
variable {Z X s i j k n d N r g q p a b M H : ℕ} {x y : ℝ} {c t u : ℤ}

theorem seed (pk : 0 < k) (h : IsCoprime c (k:ℤ)) (n r : ℕ) :
    ∃ i : ℕ, n ≤ i ∧ i < n+k ∧ ((k:ℤ) ∣ i*c-r) := by
  obtain ⟨u,v,hu⟩ := h
  let a := r*u-n
  let b := a % (k:ℤ)
  have kp : (0:ℤ) < k := by exact_mod_cast pk
  have pb : 0 ≤ b := Int.emod_nonneg _ kp.ne'
  have sb : b < k := Int.emod_lt_of_pos _ kp
  refine ⟨n+b.toNat,by omega,by omega,?_⟩
  rw [Nat.cast_add,Int.toNat_of_nonneg pb]
  refine ⟨-((r:ℤ)*v+c*(a/k)),?_⟩
  unfold b
  have d := Int.emod_add_mul_ediv a k
  have e : n+a=(r:ℤ)*u := by unfold a; ring
  linear_combination c*d+c*e+r*hu

theorem distinct_small (a : i < k) (b : j < k)
    (e : (k:ℤ) ∣ t-(i:ℤ)) (f : (k:ℤ) ∣ t-(j:ℤ)) : i=j := by
  have d : (k:ℤ) ∣ (j:ℤ)-i := by simpa using dvd_sub e f
  have h : (i:ℤ) % k = (j:ℤ) % k := Int.modEq_iff_dvd.mpr d
  have h' : i%k=j%k := by exact_mod_cast h
  simpa only [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using h'

def indices (x : ℝ) (Z : ℕ) : Finset ℕ := by
  classical
  exact (Icc (Z^93) (Z^95)).filter (Hit x Z)

theorem mem (v : i ∈ indices x Z) : Z^93 ≤ i ∧ i ≤ Z^95 ∧ Hit x Z i := by
  simpa only [indices,mem_filter,mem_Icc,and_assoc] using v

theorem Mesh.exists_at (m : Mesh x Z k c) (z : 4 ≤ Z)
    (lo : j ≤ Z^95/(2*k)) (hi : r ≤ k/(2*Z^6)) :
    ∃ i ∈ indices x Z, Z^93+j*k ≤ i ∧ i < Z^93+j*k+k ∧ ((k:ℤ) ∣ i*c-r) := by
  have pk := (Nat.zero_le _).trans_lt m.low
  have pz : 0 < Z := by omega
  obtain ⟨i,li,ui,d⟩ := seed pk m.inv (Z^93+j*k) r
  have ub : i ≤ Z^95 := by
    have w := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*k)).mp lo
    have a := payoff (by omega) z (by decide : 93 < 95)
    have b := payoff (by omega) z (by decide : 80 < 95)
    have h := m.high
    rw [show j*(2*k)=2*(j*k) by ring] at w
    omega
  refine ⟨i,?_,li,ui,d⟩
  obtain ⟨t,e⟩ := d
  classical
  unfold indices
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ub⟩,m.hit (by omega) ub (t:=t) ?_⟩
  rw [show i*c-(k:ℤ)*t = r by linarith,abs_of_nonneg (Int.natCast_nonneg _)]
  have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*Z^6)).mp hi
  rw [mul_comm]
  exact_mod_cast h

#print axioms Mesh.exists_at

end
end Patch

end ThreeCubesResearch.QC
