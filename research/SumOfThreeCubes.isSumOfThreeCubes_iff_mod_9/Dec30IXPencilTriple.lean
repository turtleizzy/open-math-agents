import Dec30IXPencilPlane

/-! Producing a small integral plane from three independent quadratic laws. -/
namespace ThreeCubesResearch.IX.Pencil

open ThreeCubesResearch.IX.Span

def zero : Conic := ⟨⟨0,0,0⟩,⟨0,0⟩⟩

theorem mix_bound {p q r : Conic} {i j k H B U V : ℤ}
    (hb : 0 < B) (hp : Bound p H) (hq : Bound q H) (hr : Bound r H)
    (hi : |B^3*i| ≤ 2*U*V) (hj : |B^3*j| ≤ 2*U*V)
    (hk : |B^3*k| ≤ 2*U*V) : Bound (mix i j k p q r) (3*((2*U*V)/(B^3))*H) := by
  let C := 2*U*V/(B^3)
  have hB : 0 < B^3 := by positivity
  have hH := (abs_nonneg _).trans hp.1
  have term {a x : ℤ} (ha : |B^3*a| ≤ 2*U*V) (hx : |x| ≤ H) :
      |a*x| ≤ C*H := by
    have h1 : |a| ≤ C := by
      apply (Int.le_ediv_iff_mul_le hB).mpr
      rwa [mul_comm,← abs_of_pos hB,← abs_mul]
    rw [abs_mul]
    exact mul_le_mul h1 hx (abs_nonneg _) ((abs_nonneg _).trans h1)
  have add {x y z : ℤ} (hx : |x| ≤ H) (hy : |y| ≤ H) (hz : |z| ≤ H) :
      |i*x + j*y + k*z| ≤ 3*C*H := by
    have m := (abs_add_le _ _).trans (add_le_add (term hi hx) (term hj hy))
    have n := (abs_add_le _ _).trans (add_le_add m (term hk hz))
    linarith
  exact ⟨add hp.1 hq.1 hr.1,add hp.2.1 hq.2.1 hr.2.1,
    add hp.2.2.1 hq.2.2.1 hr.2.2.1,add hp.2.2.2.1 hq.2.2.2.1 hr.2.2.2.1,
    add hp.2.2.2.2 hq.2.2.2.2 hr.2.2.2.2⟩

theorem plane_from_three {p q r : Conic} {f g : L} {w : Q} {B s U V H c : ℤ}
    (hb : 0 < B) (hf : f.det g = 1)
    (hp : Sample B s U V (p.eval (-f.y) f.x))
    (hq : Sample B s U V (q.eval (-f.y) f.x))
    (hr : Sample B s U V (r.eval (-f.y) f.x))
    (hn : (p.eval (-f.y) f.x).det (q.eval (-f.y) f.x) ≠ 0)
    (np : Bound p H) (nq : Bound q H) (nr : Bound r H)
    (wp : B^2 ∣ p.on w) (wq : B^2 ∣ q.on w) (wr : B^2 ∣ r.on w)
    (hw : f.val w.x w.y = B*c) (hc : IsCoprime B c)
    (indep : ∀ i j k, k ≠ 0 → mix i j k p q r ≠ zero) :
    ∃ l : Q, l ≠ ⟨0,0,0⟩ ∧ B ∣ plane l w ∧
      max |f.x| |f.y| * |l.x| ≤ 2*(3*(2*U*V/B^3)*H) ∧
      max |f.x| |f.y| * |l.y| ≤ 2*(3*(2*U*V/B^3)*H) ∧
      max |f.x| |f.y| * |l.z| ≤ 3*(2*U*V/B^3)*H := by
  obtain ⟨i,j,k,hk,hi,hj,h3,he⟩ := triple hb.ne' hp hq hr hn
  obtain ⟨l,ha,hd⟩ := factor_at hf he
  have hw' : B^2 ∣ (mix i j k p q r).on w := by
    rw [mix_on]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right wp _) (dvd_mul_of_dvd_right wq _))
      (dvd_mul_of_dvd_right wr _)
  refine ⟨l,?_,quotient_order ha hd hb.ne' hc hw hw',
    quotient_bound ha hd (mix_bound hb np nq nr hi hj h3)⟩
  intro hl
  have hz : mix i j k p q r = ⟨f.op ⟨l.x,l.y⟩,L.scale l.z f⟩ := by rw [ha,hd]
  apply indep i j k hk
  rw [hz,hl]
  simp [zero,L.op,L.scale]

#print axioms mix_bound
#print axioms plane_from_three

end ThreeCubesResearch.IX.Pencil
