import Dec30IXPencilMinor

/-! Extracting an integral plane with full precision from the three-conic combination. -/
namespace ThreeCubesResearch.IX.Pencil

open ThreeCubesResearch.IX.Span

def Bound (p : Conic) (H : ℤ) : Prop :=
  |p.a.x| ≤ H ∧ |p.a.y| ≤ H ∧ |p.a.z| ≤ H ∧ |p.d.x| ≤ H ∧ |p.d.y| ≤ H

theorem product_bound {x y a b H : ℤ} (hx : |x*a| ≤ H) (hy : |y*b| ≤ H)
    (hz : |x*b+y*a| ≤ H) :
    max |x| |y| * |a| ≤ 2*H ∧ max |x| |y| * |b| ≤ 2*H := by
  have hh := (abs_nonneg _).trans hx
  rcases le_total |y| |x| with h|h
  · rw [max_eq_left h]
    have hu : |y*a| ≤ H := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg a)).trans (by rwa [← abs_mul])
    have hv : |x*b| ≤ H+H := by
      calc
        _ = |x*b+y*a-y*a| := by rw [add_sub_cancel_right]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add hz hu)
    rw [← abs_mul,← abs_mul]
    constructor <;> omega
  · rw [max_eq_right h]
    have hu : |x*b| ≤ H := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg b)).trans (by rwa [← abs_mul])
    have hv : |y*a| ≤ H+H := by
      calc
        _ = |x*b+y*a-x*b| := by rw [add_sub_cancel_left]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add hz hu)
    rw [← abs_mul,← abs_mul]
    constructor <;> omega

theorem factor_at {p : Conic} {f g : L} (hfg : f.det g = 1)
    (h : p.eval (-f.y) f.x = ⟨0,0⟩) :
    ∃ l : Q, f.op ⟨l.x,l.y⟩ = p.a ∧ L.scale l.z f = p.d := by
  obtain ⟨u,hu⟩ := Q.at_zero (c := p.a) hfg (congrArg L.x h)
  obtain ⟨v,hv⟩ := L.at_zero (e := p.d) hfg (congrArg L.y h)
  exact ⟨⟨u.x,u.y,v⟩,hu,hv⟩

theorem on_plane {p : Conic} {f : L} {l : Q}
    (ha : f.op ⟨l.x,l.y⟩ = p.a) (hd : L.scale l.z f = p.d) (w : Q) :
    p.on w = f.val w.x w.y * plane l w := by
  simp only [Conic.on,graph,←ha,←hd,L.op,L.scale,Q.val,L.val,plane]
  ring

theorem quotient_bound {p : Conic} {f : L} {l : Q} {H : ℤ}
    (ha : f.op ⟨l.x,l.y⟩ = p.a) (hd : L.scale l.z f = p.d)
    (h : Bound p H) :
    max |f.x| |f.y| * |l.x| ≤ 2*H ∧ max |f.x| |f.y| * |l.y| ≤ 2*H ∧
    max |f.x| |f.y| * |l.z| ≤ H := by
  simp only [Bound,←ha,←hd,L.op,L.scale] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  obtain ⟨u,v⟩ := product_bound h1 h3 h2
  refine ⟨u,v,?_⟩
  rw [mul_comm, mul_max_of_nonneg _ _ (abs_nonneg _)]
  exact max_le (by rwa [← abs_mul]) (by rwa [← abs_mul])

theorem quotient_order {p : Conic} {f : L} {l w : Q} {B c : ℤ}
    (ha : f.op ⟨l.x,l.y⟩ = p.a) (hd : L.scale l.z f = p.d)
    (hB : B ≠ 0) (hc : IsCoprime B c)
    (hf : f.val w.x w.y = B*c) (hv : B^2 ∣ p.on w) : B ∣ plane l w := by
  rw [on_plane ha hd, hf,mul_assoc,sq] at hv
  exact hc.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hB).mp hv)

#print axioms product_bound
#print axioms factor_at
#print axioms on_plane
#print axioms quotient_bound
#print axioms quotient_order

end ThreeCubesResearch.IX.Pencil
