import Dec29BlockWindow

/-! Contact with a spanning set implies contact with the displacement up to a small integer multiplier. -/
namespace ThreeCubesResearch.Block

open Stride

variable {s : Path} {j J : ℕ} {n m : ℤ} {X W : Vec}

theorem LocalSpan.contact (q : LocalSpan s j W) (w : Ready s n J) (hj : J≤ j)
    (h : ∀ i ≥ j, m ∣ 3*polar (s.step i) X) :
    ∃ l : ℤ, l≠0 ∧ Bits (j/100) l ∧ m∣l*polar W X := by
  have big := w.large
  have act : ∃ i, j≤ i ∧ i<32*j ∧ s.step i≠0 := by
    by_contra! z
    have k := w.gap hj (by omega : j<32*j) (fun t a b => z t a.le b)
    omega
  obtain ⟨i,li,ui,ni⟩ := act
  have wi := w.short i (by omega)
  have three : Bits 2 3 := by norm_num [Bits]
  by_cases d : ∃ k, j≤ k ∧ k<32*j ∧ cross (s.step k) (s.step i)≠0
  · obtain ⟨k,lk,uk,nk⟩ := d
    have wk := w.short k (by omega)
    have f : det (s.step k) (s.step i) W = 0 := q _ _ (wk.mono (by omega)) (wi.mono (by omega))
      (fun t lt ut => w.local_det hj lk li lt (by omega) (by omega) (by omega))
    obtain ⟨r,e⟩ := exists_coord nk
    refine ⟨3*cross (s.step k) (s.step i) r,mul_ne_zero (by decide) e,
      (three.mul (wk.cross wi r)).mono (by omega),?_⟩
    rw [mul_assoc,det_polar f,mul_add, mul_left_comm 3 (cross W (s.step i) r),
      mul_left_comm 3 (cross (s.step k) W r)]
    exact dvd_add (dvd_mul_of_dvd_right (h _ lk) _) (dvd_mul_of_dvd_right (h _ li) _)
  push Not at d
  have f := q.parallel (wi.mono (by omega)) d
  obtain ⟨r,e⟩ := exists_coord ni
  refine ⟨3*s.step i r,mul_ne_zero (by decide) e,(three.mul (wi r)).mono (by omega),?_⟩
  rw [mul_assoc,coord_move f,mul_left_comm]
  exact dvd_mul_of_dvd_right (h _ li) _

#print axioms LocalSpan.contact

end ThreeCubesResearch.Block
