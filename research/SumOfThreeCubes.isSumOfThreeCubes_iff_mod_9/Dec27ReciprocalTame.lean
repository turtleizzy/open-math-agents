import Dec27ReciprocalFinite
import Dec27ReciprocalPlane
import ResidualPadic
import InertPrimeCancellation
import Mathlib.RingTheory.Coprime.Basic

/-! Local integrality of a product of two values of the same diagonal form. -/
namespace ThreeCubesResearch.ReciprocalPlane
open ResidualPadic

variable {p : ℕ} [Fact p.Prime] {d z n a c : ℤ}

private theorem primitive_mod (h : IsCoprime a c) (hc : (c:ZMod p)=0) :
    (a:ZMod p)≠0 := by
  obtain ⟨r,s,e⟩ := h
  have f := congrArg (fun t : ℤ => (t:ZMod p)) e
  intro ha
  simp [hc,ha] at f

private theorem regular_at {m k : ZMod p} (hm : m≠0) (hk : k≠0)
    (h3 : (3:ZMod p)≠0) (h : ∃ u v : ZMod p, u^3+m*v^3=k) :
    ∃ u v : ZMod p, u^3+m*v^3=k ∧ (3*u^2≠0 ∨ 3*m*v^2≠0) := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u,v,e,?_⟩
  by_cases hu : u=0
  · have hv : v≠0 := by intro hv; apply hk; simpa [hu,hv] using e.symm
    exact Or.inr (mul_ne_zero (mul_ne_zero h3 hm) (pow_ne_zero _ hv))
  · exact Or.inl (mul_ne_zero h3 (pow_ne_zero _ hu))

private theorem avoids_zero {t : ZMod p} (h : ¬ ∃ v, v^3=t)
    (hac : IsCoprime a c) : t*(a:ZMod p)^3-(c:ZMod p)^3≠0 := by
  intro he
  have ha : (a:ZMod p)≠0 := by
    intro ha
    have hc : (c:ZMod p)=0 := by simpa [ha] using he
    exact primitive_mod hac hc ha
  apply h
  refine ⟨(c:ZMod p)/a,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ ha)]
  linear_combination -he

def Seven (d n : ℤ) : Prop := (n:ZMod 7)=0 ∨ ¬ ∃ v : ZMod 7, v^3=d

theorem local_tame (h3 : p≠3) (h7 : Seven d n) (hn : n=z^3+d)
    (hzd : IsCoprime z d) (hac : IsCoprime a c) :
    ∃ u v : ℤ_[p], u^3+(d:ℤ_[p])*v^3=↑(n*H a c d) := by
  have nz := prime_ne_zero (p:=p) (q:=3) (by decide) h3
  norm_num at nz
  by_cases hd : (d:ZMod p)=0
  · have hz := primitive_mod hzd hd
    obtain ⟨w,hw⟩ := simple (p:=p) 1 (-n) z
      (by rw [hn];push_cast;rw [hd];ring)
      (by simpa using mul_ne_zero nz (pow_ne_zero 2 hz))
    push_cast at hw
    refine ⟨-c*w,a*w,?_⟩
    unfold H
    push_cast
    linear_combination ((d:ℤ_[p])*a^3-c^3)*hw
  apply lift
  by_cases cube : ∃ v : ZMod p, v^3=d
  · by_cases ht : ((n*H a c d : ℤ):ZMod p)=0
    · obtain ⟨v,hv⟩ := cube
      refine ⟨-v,1,?_,Or.inr ?_⟩
      · rw [ht];linear_combination -hv
      · simpa using mul_ne_zero nz hd
    by_cases big : 11≤p
    · exact regular big hd ht
    have hp : p.Prime := Fact.out
    have sm : p%3=2 ∨ p=7 := by
      have := hp.two_le
      interval_cases p <;> first | omega | (revert hp; decide)
    rcases sm with hi|rfl
    · apply regular_at hd ht nz
      obtain ⟨v,hv⟩ := (InertPrimeCancellation.cube_bijective hi).surjective
        ((n*H a c d : ℤ):ZMod p)
      exact ⟨v,0,by simpa using hv⟩
    · rcases h7 with h|h
      · exact (ht (by rw [Int.cast_mul,h,zero_mul])).elim
      · exact (h cube).elim
  · have nt : ((n*H a c d : ℤ):ZMod p)≠0 := by
      have hnz : (n:ZMod p)≠0 := by
        intro h
        rw [hn] at h
        push_cast at h
        exact cube ⟨-z,by linear_combination -h⟩
      rw [Int.cast_mul]
      refine mul_ne_zero hnz ?_
      unfold H
      push_cast
      exact avoids_zero cube hac
    exact regular_at hd nt nz (represent cube _)

#print axioms local_tame
end ThreeCubesResearch.ReciprocalPlane
