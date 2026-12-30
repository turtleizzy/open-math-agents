import Dec30NXCommonReady

/-! The congruence model when all entries and all marks approach one. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis} {goal : ι → ℤ}
variable {p : ℕ} [hp : Fact p.Prime] {n : ℤ} {k : ℕ}

theorem base (ad : Positive n) (i : ∀ j, EqE ((p:ℤ)^12) 1 (U j))
    (h : ∀ j, (1:ℤ) ≡ goal j [ZMOD (p:ℤ)^12]) : Model n ((p:ℤ)^k) U goal := by
  have q := Nat.prime_iff_prime_int.mp hp.out
  have d := pow_dvd_pow (p:ℤ) (by omega : 12≤k+12)
  have b := pow_dvd_pow (p:ℤ) (by omega : k≤k+12)
  obtain ⟨x,z,s,t,w,f,l⟩ := ready ad p (k+12) (by omega)
  have u := whole_one i
  have u3 := u.of_dvd (pow_dvd_pow _ (by decide : 3≤12))
  obtain ⟨Z,g⟩ := Sync.divide ((near_unit u3).pow_right (n:=k+12)) (line x)
  have e : EqE ((p:ℤ)^12) (line x) Z := by
    simpa using (g.symm.of_dvd d).trans (u.symm.mul_right Z)
  have a (j : ι) : EqE ((p:ℤ)^12) (line x) (others U j*Z) := by
    exact e.trans (by simpa using (others_one i j).mul_right Z)
  choose R r o using fun j => near_aim q w (a j) (h j) k
  have v := whole_one r
  obtain ⟨W,m⟩ := Sync.divide ((near_unit v).pow_right (n:=k+12)) Z
  have uv : EqE ((p:ℤ)^3) 1 (whole U*whole R) := by simpa using u3.mul v
  have vw : EqE ((p:ℤ)^(k+12)) (line x) (whole U*whole R*W) := by
    rw [mul_assoc];exact g.symm.trans (m.symm.mul_left _)
  refine ⟨Z,W,z,R,bound_prime q s _,bound_prime q ?_ _,m.symm.of_dvd b,?_,
    (f.trans (g.symm.norm.sub_left n)).of_dvd b,image_reduce (image_remove q uv vw l) b,
    fun j => (near_unit (r j)).pow_right,fun j => image_near q (r j) n,o⟩
  · exact fun r => t ((e.norm.of_dvd (pow_dvd_pow _ (by decide))).dvd_iff.mpr r)
  simpa [line,mark] using (g.symm.of_dvd b).mark'

#print axioms base

end Common

end ThreeCubesResearch.NX
