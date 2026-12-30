import Dec30NXSolidImages

/-! Control of both valuations on the pair-sum-one curve. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p n x z : ℤ} {k : ℕ}

theorem pow_not {j : ℕ} (h : ¬p∣x) (i : j≠0) : ¬p^j∣x :=
  fun e => h ((dvd_pow_self _ i).trans e)

theorem not_unit_pow (h : Prime p) (m : ℕ) : ¬p^(m+1)∣p^m := by
  intro t
  rw [pow_succ,show p^m=p^m*1 from (mul_one _).symm] at t
  have d : p∣1 := (mul_dvd_mul_iff_left (pow_ne_zero _ h.ne_zero)).mp (by simpa using t)
  exact h.not_isUnit (isUnit_of_dvd_one d)

theorem seed_one (h : Prime p) (d : Toric.Local p (n-1))
    (v : ¬p∣n-1) (w : k≠0) : Seed n (p^k) := by
  obtain ⟨y,e⟩ := at_root d k
  have j : ¬p∣y := fun i => v ((e.of_dvd (dvd_pow_self _ w)).dvd_iff.mp
    (dvd_pow i (by decide)))
  have b : line 1=1 := by decide +kernel
  apply from_image (x:=1) (z:=y) h k (pow_not j (by decide))
  · rw [b,map_one]
    exact pow_not (fun i => h.not_isUnit (isUnit_of_dvd_one i)) (by decide)
  · simpa [b] using e
  rw [b]
  exact image_one _ _

theorem thin_line (h : Prime p) (i : ¬p∣3) (x : ℤ) :
    ∃ y : ℤ, x ≡ y [ZMOD p] ∧ ¬p^2∣(line y).norm := by
  by_cases a : p^2∣(line x).norm
  · refine ⟨x+p,Int.modEq_iff_dvd.mpr (by simp),?_⟩
    intro b
    obtain ⟨r,u⟩ := a
    obtain ⟨s,v⟩ := b
    rw [line_formula] at u v
    have j : p∣6*x-3 := by
      refine ⟨s-r-3,?_⟩
      apply mul_left_cancel₀ h.ne_zero
      linear_combination v-u
    obtain ⟨t,w⟩ := j
    apply i
    exact ⟨12*p*r-t*(6*x-3),by linear_combination 12*u-(6*x-3)*w⟩
  exact ⟨x,Int.ModEq.refl _,a⟩

theorem residue_y (h : Prime p) (i : ¬p∣3) (e : z^3 ≡ n-(line x).norm [ZMOD p])
    (v : ¬p∣z) (w : k≠0) :
    ∃ a b : ℤ, ¬p^3∣b ∧ ¬p^2∣(line a).norm ∧ b^3 ≡ n-(line a).norm [ZMOD p^k] := by
  obtain ⟨y,q,r⟩ := thin_line h i x
  have t := e.trans ((line_cong q).norm.sub_left n)
  have j := (h.coprime_iff_not_dvd.mpr v).symm
  obtain ⟨s,m⟩ := at_root (Toric.away_cube t.dvd j (h.coprime_iff_not_dvd.mpr i).symm) k
  refine ⟨y,s,pow_not ?_ (by decide),r,m⟩
  intro g
  have u := ((m.of_dvd (dvd_pow_self _ w)).trans t.symm).dvd_iff.mp (dvd_pow g (by decide))
  exact v (h.dvd_of_dvd_pow u)

#print axioms seed_one
#print axioms thin_line
#print axioms residue_y

end Solid

end ThreeCubesResearch.NX
