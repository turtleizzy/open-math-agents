import Dec31FRFactor

/-! Third intersection for an integral line tangent at a rational point.
The direction lies on an explicit quartic attached to that intersection. -/

namespace ThreeCubesResearch.FR
open Stride
set_option maxHeartbeats 700000

variable {n D u c d : ℤ} {A E N L R : Vec}

structure Companion (n D : ℤ) (A N : Vec) (c r : ℤ) (B : Vec) : Prop where
  level : cube B = n*c^3
  size_identity : cube N = D^2*c
  collinear : c • A - D • B = r • N
  mixed₁ : 3*polar B N = -2*r*D*c
  mixed₂ : 3*polar N B = r^2*c

theorem Pieces.companion (h : Pieces n D u c d E N) (g : A = u • N + D • E) :
    Companion n D A N c (u*c+D*d) ((-d) • N + c • E) := by
  refine ⟨?_,h.top,?_,?_,?_⟩
  · have a := h.factor (-d) c
    rw [show c*(-d)+d*c=0 by ring,mul_zero] at a
    exact sub_eq_zero.mp a
  · ext i
    simp [g]
    ring
  · rw [show 3*polar ((-d) • N + c • E) N = -3*d*cube N+c*(3*polar E N) by
      simp [cube,polar]; ring,h.top,h.upper]
    ring
  rw [show 3*polar N ((-d) • N + c • E) = 3*d^2*cube N -2*d*c*(3*polar E N)+
      c^2*(3*polar N E) by simp [cube,polar]; ring,h.top,h.upper,h.lower]
  ring

theorem Companion.quartic {r : ℤ} {B : Vec} (s : Companion n D A N c r B) :
    3*polar B N^2 = 4*polar N B*cube N := by
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  rw [show 3*(3*polar B N^2) = (3*polar B N)^2 by ring,
    show 3*(4*polar N B*cube N) = 4*(3*polar N B)*cube N by ring,
    s.size_identity,s.mixed₁,s.mixed₂]
  ring

theorem aligned_line (h : dot L N = 1) (g : ∀ i, D ∣ cross A N i) :
    ∃ E : Vec, A = dot L A • N + D • E := by
  have j (i k : Fin 3) : D ∣ A i*N k - A k*N i := by
    have a := g 0
    have b := g 1
    have c := g 2
    simp [cross] at a b c
    fin_cases i <;> fin_cases k <;> simp <;>
      first | assumption | rw [← neg_sub, dvd_neg]; assumption
  have w (i : Fin 3) : D ∣ A i-dot L A*N i := by
    convert dvd_add (dvd_add (dvd_mul_of_dvd_right (j i 0) (L 0))
      (dvd_mul_of_dvd_right (j i 1) (L 1))) (dvd_mul_of_dvd_right (j i 2) (L 2)) using 1 <;> try rfl
    unfold dot at h ⊢
    linear_combination -A i*h
  choose E hE using w
  refine ⟨E,?_⟩
  ext i
  simpa [add_comm, sub_eq_iff_eq_add] using hE i

theorem aligned_unit {k : ℤ} (g : A = u • N + D • E)
    (a : dot R A + k*D = 1) : IsCoprime u D := by
  refine ⟨dot R N, dot R E+k,?_⟩
  simp [g,dot] at a ⊢
  linear_combination a

theorem get_companion {k : ℤ} (p : 1 < D) (l : dot L N = 1) (a : dot R A+k*D = 1)
    (g : ∀ i, D ∣ cross A N i) (f : cube A = n*D^3) (t : polar N A = 0) :
    ∃ c r B, Companion n D A N c r B := by
  obtain ⟨E,h⟩ := aligned_line l g
  have v := aligned_unit h a
  have e : dot L A ≠ 0 := by
    intro z
    rw [z] at v
    obtain ⟨i,j,w⟩ := v
    rw [mul_zero,zero_add] at w
    have : IsUnit D := isUnit_of_dvd_one ⟨j,by rw [mul_comm,w]⟩
    rw [Int.isUnit_iff] at this
    omega
  obtain ⟨c,d,b⟩ := split_line v e (by omega) h f t
  exact ⟨_,_,_,b.companion h⟩

#print axioms Companion.quartic
#print axioms get_companion

end ThreeCubesResearch.FR
