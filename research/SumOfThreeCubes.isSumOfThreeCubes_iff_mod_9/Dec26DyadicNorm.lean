import InertResidualFactors
import Mathlib.Tactic.NormNum.Prime

/-! A primitive Eisenstein norm, after taking out ordinary cubes.
The relevant prime norm factors have a generator u+3v+6vω. -/
namespace ThreeCubesResearch.DyadicNorm
open EisensteinResidual EisensteinCube InertResidualFactors QuadraticAlgebra

def Principal (p : ℕ) : Prop := ∃ u v : ℤ, (p:ℤ)=u^2+27*v^2

theorem prime_of_norm {z : Eis} (h : Prime z.norm) : Prime z := by
  have irr := h.irreducible
  apply Irreducible.prime
  refine ⟨fun hu => irr.not_isUnit (isUnit_iff_norm_isUnit.mp hu),?_⟩
  intro a b he
  have h' : z.norm=a.norm*b.norm := by rw [he,map_mul]
  exact (irr.isUnit_or_isUnit h').imp isUnit_iff_norm_isUnit.mpr isUnit_iff_norm_isUnit.mpr

theorem factor {p : ℕ} (hp : p.Prime) (h : Principal p) {C : Eis}
    (hd : (p:ℤ) ∣ C.norm) :
    ∃ A B : Eis, C=A*B ∧ A.norm=(p:ℤ) ∧ (6:ℤ)∣A.im := by
  obtain ⟨u,v,hp'⟩ := h
  let P : Eis := ⟨u+3*v,6*v⟩
  have hn : P.norm=(p:ℤ) := by
    rw [hp',norm_formula]
    dsimp [P]
    ring
  have prime := prime_of_norm (z:=P) (hn.symm ▸ Nat.prime_iff_prime_int.mp hp)
  have hd' : P ∣ C * star C := by
    rw [← algebraMap_norm_eq_mul_star]
    obtain ⟨a,ha⟩ := hd
    rw [ha, ← hn, map_mul, algebraMap_norm_eq_mul_star]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rcases prime.dvd_or_dvd hd' with ⟨B,hB⟩|⟨B,hB⟩
  · exact ⟨P,B,hB,hn,⟨v,rfl⟩⟩
  · refine ⟨star P,star B,?_,by simpa using hn,⟨-v,?_⟩⟩
    · simpa only [star_star,star_mul'] using congrArg star hB
    · simp [P]

theorem im_mul_dvd {k : ℤ} {A B : Eis} (hA : k∣A.im) (hB : k∣B.im) :
    k∣(A*B).im := by
  rw [im_mul]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_left hA _))
    (dvd_mul_of_dvd_right hB _)

theorem im_cancel {A B : Eis} (hA : 3 ∣ A.im) (h : 3 ∣ (A*B).im)
    (hn : ¬3 ∣ A.norm) : 3∣B.im := by
  have hc : ¬3 ∣ A.re := by
    intro hr
    apply hn
    rw [norm_formula]
    exact dvd_add (dvd_sub (dvd_pow hr (by decide)) (dvd_mul_of_dvd_left hr _))
      (dvd_pow hA (by decide))
  have hv : 3 ∣ A.re*B.im := by
    rw [im_mul] at h
    exact (dvd_add_left (dvd_mul_of_dvd_left hA B.re)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA (-1:ℤ)) B.im)).mp h)
  exact (Int.prime_three.dvd_or_dvd hv).resolve_left hc

theorem im_cube (A : Eis) : (6:ℤ)∣(A^3).im := by
  have he : (A^3).im=3*A.re*A.im*(A.re-A.im) := by
    simp [pow_succ,re_mul,im_mul]
    ring
  have hd : (2:ℤ)∣A.re*A.im*(A.re-A.im) := by
    by_cases ha : (2:ℤ)∣A.re
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _
    by_cases hb : (2:ℤ)∣A.im
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
    exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by linear_combination he + 3*hk⟩

theorem cube_case {C : Eis} (cop : IsCoprime C (star C)) (hn : ¬3∣C.norm)
    (him : 3∣C.im) {w : ℤ} (hc : C.norm=w^3) : (6:ℤ)∣C.im := by
  have prod : C*star C=(w:Eis)^3 := by
    rw [←algebraMap_norm_eq_mul_star,hc]; simp
  obtain ⟨d,e,he⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have h6 := im_cube d
  have h3 : (3:ℤ)∣(d^3).im := dvd_trans (by decide : (3:ℤ)∣6) h6
  have hn' : ¬(3:ℤ)∣(d^3).norm := by
    intro hh
    apply hn
    rw [←he,map_mul]
    exact dvd_mul_of_dvd_left hh _
  have hu := im_cancel (B:=(e:Eis)) h3 (he.symm ▸ him) hn'
  have hz : (e:Eis).im=0 := by
    have hh := unit_cases e
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hh
    rcases hh with h|h|h|h|h|h <;> rw [h.2] at hu ⊢ <;> norm_num at *
  rw [← he]
  exact im_mul_dvd h6 (hz.symm ▸ dvd_zero _)

end ThreeCubesResearch.DyadicNorm
