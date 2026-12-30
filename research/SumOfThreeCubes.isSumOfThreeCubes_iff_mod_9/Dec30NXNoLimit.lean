import Dec30NXScaled

/-! An integer value tending to zero forces a forbidden common zero. This rules out an infinite branch with nonzero limiting ratio. -/

namespace ThreeCubesResearch.NX
open Polynomial Filter Topology

set_option maxHeartbeats 2000000

namespace Root.Runge

noncomputable def ratio (Z c : ℤ) : ℝ := (Z:ℝ)/c
noncomputable def invC (c : ℤ) : ℝ := 1/(c:ℝ)

theorem invC_pos {c : ℤ} (h : 0<c) : 0 < invC c := by unfold invC; positivity

theorem Cleared.vanish {D : ℕ} {f : ℝ → ℝ → ℝ} {Z c : ℕ → ℤ} (hf : Cleared D f)
    (hc : ∀ i, 0<c i)
    (h : Tendsto (fun i => (c i:ℝ)^D*f (ratio (Z i) (c i)) (invC (c i))) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, f (ratio (Z i) (c i)) (invC (c i))=0 := by
  obtain ⟨A,ha,clears⟩ := hf
  have small := ((h.const_mul (A:ℝ)).abs).eventually
    (gt_mem_nhds (by simp : |(A:ℝ)*0|<1))
  filter_upwards [small] with i hi
  obtain ⟨k,hk⟩ := clears (Z i) (c i) (hc i)
  change (k:ℝ)=A*((c i:ℝ)^D*f (ratio (Z i) (c i)) (invC (c i))) at hk
  have hlt : |(k:ℝ)|<1 := by rw [hk]; exact hi
  have hk0 : |k|<1 := by exact_mod_cast hlt
  have ke : k=0 := by have := abs_lt.mp hk0;omega
  have cpos := hc i
  rw [ke,Int.cast_zero] at hk
  exact (mul_eq_zero.mp (mul_eq_zero.mp hk.symm |>.resolve_left (by positivity))).resolve_left
    (by positivity)

theorem impossible {n Q : ℚ} (hn : n≠0) (hq : Q≠0) {Z c : ℕ → ℤ} {α : ℝ}
    (hc : ∀ i, 0<c i)
    (hx : Tendsto (fun i => ratio (Z i) (c i)) atTop (𝓝 α))
    (hw : Tendsto (fun i => invC (c i)) atTop (𝓝 0)) (hα : α≠0)
    (he : ∀ᶠ i in atTop, F n Q (ratio (Z i) (c i)) (invC (c i))=0) :
    False := by
  obtain ⟨D,S,hd,hs,hkill⟩ := adjusted (rem11 n Q)
  let P := cols S (rem11 n Q)
  have hf : Cleared D (poly D P) := poly_cleared D P hkill
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
  have hq' : (Q:ℝ)≠0 := by exact_mod_cast hq
  have hf0 : poly D P 0 0≠0 := by
    rw [poly_origin]
    change (((S*(rem11 n Q).coeff 0).coeff 0:ℚ):ℝ)≠0
    rw [mul_coeff_zero]
    exact_mod_cast mul_ne_zero hs (rem11_origin n Q hq)
  have fin := (poly_cut n Q D P).finite hn' hq' hf0
  obtain ⟨T,ht⟩ := poly_eq S D n Q
  have vanish : ∀ᶠ i in atTop, poly D P (ratio (Z i) (c i)) (invC (c i))=0 := by
    refine hf.vanish hc ((scaled_lim n Q D S T hx hw hα).congr' ?_)
    filter_upwards [he,hx.eventually_ne hα] with i hi hi'
    have hci := hc i
    have inv : (c i:ℝ)*invC (c i)=1 := by unfold invC;field_simp
    exact (scaled_eq n Q D S T _ _ _ hd hi' inv hi).symm.trans
      (congrArg ((c i:ℝ)^D*·) (ht _ _ hi).symm)
  have mem := (fin.sdiff (t:={0})).isClosed.mem_of_tendsto hw (by
    filter_upwards [he,vanish] with i hi hv
    exact ⟨⟨_,hi,hv⟩,(invC_pos (hc i)).ne'⟩)
  exact mem.2 rfl

#print axioms Cleared.vanish
#print axioms impossible
end Root.Runge

end ThreeCubesResearch.NX
