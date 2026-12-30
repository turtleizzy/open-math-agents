import Dec30IXSpanColumn

/-! Two transition quadratics after removing primitive linear factors. -/
namespace ThreeCubesResearch.IX.Span

open Matrix

def L.op (r s : L) : Q := ⟨r.x*s.x,r.x*s.y+r.y*s.x,r.y*s.y⟩
def L.scale (c : ℤ) (r : L) : L := ⟨c*r.x,c*r.y⟩
def L.det (r s : L) : ℤ := r.x*s.y-r.y*s.x

theorem restrict_lift {a j p : Q} {d : L} {r : ℤ}
    (h : restrict a d p = Q.scale r j) (e : L) :
    InSpan a d (col (L.scale r e) j) := by
  have eq : col (L.scale r e) j = col e (Q.scale r j) := by
    funext i
    fin_cases i <;> simp [col, L.scale, Q.scale] <;> ring
  rw [eq,← h]
  refine ⟨L.scale p.z e, L.op e ⟨-p.x,-p.y⟩, ?_⟩
  funext i
  fin_cases i <;> simp [col, L.scale, L.op, restrict] <;> ring

theorem four_lifts {a : Q} {d : L} (hd : d.y ≠ 0)
    {w x y z : V} (hw : InSpan a d w) (hx : InSpan a d x)
    (hy : InSpan a d y) (hz : InSpan a d z) :
    res21 a d ∣ (four w x y z).det := by
  apply lifts (w := ![w,x,y,z]) hd
  intro i
  fin_cases i
  · exact hw
  · exact hx
  · exact hy
  · exact hz

set_option maxHeartbeats 1200000 in
theorem det_four (j k : Q) (f g u v : L) :
    (four (col f j) (col g j) (col u k) (col v k)).det =
     f.det g * u.det v * res22 j k := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, four, col, res22, L.det, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem L.det_scale (f g : L) (r : ℤ) : f.det (L.scale r g) = r*(f.det g) := by
  simp only [L.det, L.scale]
  ring

theorem two_cuts {a j k p q : Q} {d f g u v : L} {r s : ℤ}
    (hd : d.y ≠ 0) (hfg : f.det g = 1) (huv : u.det v = 1)
    (hf : InSpan a d (col f j)) (hu : InSpan a d (col u k))
    (hj : restrict a d p = Q.scale r j) (hk : restrict a d q = Q.scale s k) :
    res21 a d ∣ r*s*res22 j k := by
  have h := four_lifts hd hf (restrict_lift hj g) hu (restrict_lift hk v)
  simpa only [det_four, L.det_scale, hfg, huv, mul_one] using h

#print axioms restrict_lift
#print axioms four_lifts
#print axioms det_four
#print axioms two_cuts

end ThreeCubesResearch.IX.Span
