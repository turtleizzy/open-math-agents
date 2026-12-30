import Dec30QCBandSupport

/-! A fixed nonzero plane cuts the active gradient lattices only at linear height. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem plane_cap (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (nz : B ≠ 0) :
    ∃ K : ℤ, 0 < K ∧ ∀ q x, Supported S q → (q:ℤ) ∣ x*polar B (T q) → (q:ℤ) ∣ x*K := by
  apply assemble
  intro p b
  obtain ⟨hp,t⟩ := f p b
  have w : Free T p := by_contradiction fun e => t ((Local.local_iff row hp s nc).mpr e)
  obtain ⟨j,g⟩ := w B nz
  refine ⟨(p:ℤ)^j,pow_pos (by exact_mod_cast hp.pos) _,?_⟩
  intro q i x h d v
  by_cases e : i ≤ j
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ e) _
  have m : p^j ∣ q := (pow_dvd_pow p (le_of_not_ge e)).trans d
  have y : Near p j (T q) (atDepth T p j) := by
    apply Near.of_dvd
    intro r
    rw [← Nat.cast_pow]
    exact row.compatible _ _ (pow_pos hp.pos j) h.pos m r
  apply Tunnel.replace_tail hp (b := polar B (T q))
  · rw [← Nat.cast_pow]
    exact (Int.ofNat_dvd.mpr d).trans v
  intro a
  exact g (Int.modEq_zero_iff_dvd.mp ((y.polar B).symm.trans (Int.modEq_zero_iff_dvd.mpr a)))

theorem dot_mod (u : Seven.parallel q v U) (e : dot B v=0) :
    ∃ x : ℤ, (q:ℤ) ∣ x*polar B U ∧ ∀ i, (q:ℤ) ∣ v i-x*(U i)^2 := by
  obtain ⟨x,d⟩ := u
  refine ⟨x,?_,d⟩
  have k : (q:ℤ) ∣ dot B (v-x • Grad U) := Seven.dot_dvd _ d
  rw [swap_dot B,MeshContact.dot_sub,swap_dot v,swap_dot (x • Grad U),MeshContact.dot_scale,e,zero_sub,dvd_neg] at k
  exact k

theorem bound_mod (nz : v ≠ 0) (pos : 0 < K) (t : (q:ℤ) ∣ x*K)
    (d : ∀ i, (q:ℤ) ∣ v i-x*(U i)^2) : (q:ℤ) ≤ K*sz v := by
  obtain ⟨i,h⟩ := max_coord v
  have e : (q:ℤ) ∣ K*v i := by
    rw [show K*v i=K*(v i-x*(U i)^2)+x*K*(U i)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right (d i) _) (dvd_mul_of_dvd_left t _)
  have z : (q:ℤ) ∣ K*sz v := by
    rw [← h,← show |K|=K from abs_of_pos pos,← abs_mul,dvd_abs]
    exact e
  exact Int.le_of_dvd (mul_pos pos (sz_pos nz)) z

#print axioms plane_cap
#print axioms dot_mod
#print axioms bound_mod
end
end Band

end ThreeCubesResearch.QC
