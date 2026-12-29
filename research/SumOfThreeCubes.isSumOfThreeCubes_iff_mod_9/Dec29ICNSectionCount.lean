import Dec29ICNSectionJacobi

/-! One residue class obstruction for each choice of the pair. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section
open Finset
open scoped Classical

variable {K : Type*} [Field K]

private def root (x : K) : K := if h : isCubeUnit x then h.2.choose else 0

private theorem root_cube {x : K} (h : isCubeUnit x) : (root x)^3=x := by
  rw [root,dif_pos h]
  exact h.2.choose_spec

private theorem root_unit {x : K} (h : isCubeUnit x) : root x≠0 := by
  intro z
  apply h.1
  rw [← root_cube h,z]
  simp

private def make (a : K × Kˣ) : Triple K :=
  (root a.1*a.2,root (1-a.1)*a.2,-(a.2:K))

variable {p : ℕ} [hp : Fact p.Prime]

theorem ordinary_lower : (pairs p).card*(p-1) ≤ (ordset p).card := by
  let T := pairs p ×ˢ (univ : Finset (ZMod p)ˣ)
  have card : T.card=(pairs p).card*(p-1) := by
    rw [show T=pairs p ×ˢ univ from rfl,card_product,card_univ,
      ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  rw [← card]
  apply card_le_card_of_injOn make
  · rintro ⟨x,w⟩ h
    simp only [T,mem_coe,mem_product,pairs,mem_filter,mem_univ,true_and,and_true] at h
    simp only [ordset,mem_coe,mem_filter,mem_univ,true_and]
    refine ⟨mul_ne_zero (root_unit h.1) w.ne_zero,
      mul_ne_zero (root_unit h.2) w.ne_zero,neg_ne_zero.mpr w.ne_zero,?_⟩
    simp only [make,mul_pow,root_cube h.1,root_cube h.2]
    ring
  rintro ⟨x,w⟩ h ⟨y,v⟩ k e
  simp only [T,mem_coe,mem_product,pairs,mem_filter,mem_univ,true_and,and_true] at h k
  simp only [make,Prod.mk.injEq,neg_inj] at e
  obtain rfl := Units.ext e.2.2
  have he := congrArg (fun a : ZMod p => a^3) (mul_right_cancel₀ w.ne_zero e.1)
  rw [root_cube h.1,root_cube k.1] at he
  rw [he]

theorem ruled_count (ap : p%9=4) (large : 100≤p) : p^2 ≤ 72*(ruled p).card := by
  calc
    p^2 ≤ 18*(pairs p).card*(2*(p-1)) := by
      rw [sq]
      exact Nat.mul_le_mul (pair_lower ap large) (by omega)
    _ = 36*((pairs p).card*(p-1)) := by ring
    _ ≤ 36*(2*(ruled p).card) := Nat.mul_le_mul_left _ (ordinary_lower.trans (ruled_lower ap))
    _ = _ := by ring

#print axioms ordinary_lower
#print axioms ruled_count
end ThreeCubesResearch.ICN.Section
