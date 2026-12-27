import Dec27MarkedTower

/-! Leading coefficients for the coordinate, both pair invariants and the displacement. -/
namespace ThreeCubesResearch.MarkedShift
open Dickson Filter

variable {k j : ℕ} {f : ℕ → ℤ} {a : ℤ}

private theorem smaller (hf : Lead k f a) (h : k < j) : Lead j f 0 := by
  have v := hf.mul (Lead.small 1 (by omega : j-k ≠ 0))
  simpa only [Nat.add_sub_of_le h.le,mul_one,mul_zero] using v

variable (g b l d : ℤ)

theorem lead_t : Lead 1 (fun i => T g b i) (-3*g) := by
  simpa [T,mul_assoc] using (Lead.small b (by decide : 1≠0)).sub (Lead.var.scale (3*g))

theorem lead_d : Lead 2 (fun i => D g b d i) (-3*g) := by
  have ht := (lead_t g b).add (Lead.small b (by decide : 1≠0))
  simpa [D] using (Lead.small d (by decide : 1+1≠0)).add (Lead.var.mul ht)

theorem lead_c : Lead 3 (fun i => C g b l i) (27*g^2) := by
  have ht := lead_t g b
  have hz := smaller (ht.mul (Lead.const b)) (by decide : 1+0<2)
  have hv := ((ht.pow 2).add hz).add (Lead.small (b^2) (by decide : 2≠0))
  have hc := (Lead.small l (by decide : 3≠0)).add ((Lead.var.scale 3).mul hv)
  convert hc using 1 <;> first | rfl | ring

theorem lead_r : Lead 1 (fun i => R g b l d i) (3*P g b d) := by
  simpa [R] using (Lead.small (l-3*b*d) one_ne_zero).add
    ((Lead.var.scale 3).mul (Lead.const (P g b d)))

theorem lead_j : Lead 4 (fun i => J12 g b l d i) (162*g^2*P g b d) := by
  have hr := lead_r g b l d
  have hc := ((lead_c g b l).scale 2).sub (smaller hr (by decide : 1<3))
  have hj := (hr.mul hc).sub (Lead.small (4*g) (by decide : 4≠0))
  convert hj using 1 <;> first | rfl | ring

theorem lead_x : Lead 7 (fun i => X g b l d i) (-729*g^4) := by
  have hx := (((lead_d g b d).pow 2).scale 3).mul (lead_c g b l)
  convert (smaller (lead_t g b) (by decide : 1<7)).sub hx using 1 <;> first | rfl | ring

theorem lead_w : Lead 9 (fun i => W g b l d i) (-4374*g^5) := by
  have ha := lead_d g b d
  have hw := ((ha.pow 3).scale 6).mul (lead_c g b l)
  have hv := smaller ((ha.scale 3).mul (lead_t g b)) (by decide : 2+1<9)
  convert hw.sub hv using 1 <;> first | rfl | ring

#print axioms lead_j
#print axioms lead_x
#print axioms lead_w
end ThreeCubesResearch.MarkedShift
