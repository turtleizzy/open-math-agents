import Dec30QCDrawTilt

/-! The reverse gradient transport controls short tangent vectors even at exceptional primes. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

variable {q : ℕ} {c m a b D : ℤ} {u v : Vec}

theorem Aligned.pull (e : Aligned q c a b u) (f : ∀ i, v i ≡ u i [ZMOD (q:ℤ)]) :
    Aligned q c a b v := by
  constructor
  · exact (((f 0).pow 2).mul_left _).trans (e.1.trans (((f 2).pow 2).symm.mul_left _))
  exact (((f 1).pow 2).mul_left _).trans (e.2.trans (((f 2).pow 2).symm.mul_left _))

theorem Aligned.matching (e : Aligned q c a b u) (v : Vec) :
    (q:ℤ) ∣ c^2*polar v u - u 2^2*dot (back c v) (dir a b) := by
  rw [show c^2*polar v u=polar (front c (back c v)) u by simp [front,back,polar];ring]
  exact e.pair _

theorem Aligned.from_tangent (e : Aligned q c a b u)
    (s : (q:ℤ) ∣ cube u - m) (d : (q:ℤ) ∣ 3*polar v u) :
    ortho q a b ((3*c^2*m) • back c v) := by
  let w := dot (back c v) (dir a b)
  have t : (q:ℤ) ∣ 3*u 2^2*w := by
    rw [show 3*u 2^2*w = c^2*(3*polar v u)-
      3*(c^2*polar v u-u 2^2*dot (back c v) (dir a b)) by unfold w;ring]
    exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right (e.matching v) _)
  have r := e.matching u
  rw [show polar u u=cube u by simp [polar,cube];ring] at r
  have k := dvd_sub r (dvd_mul_of_dvd_right s (c^2))
  rw [show c^2*cube u-u 2^2*dot (back c u) (dir a b)- c^2*(cube u-m) =
    c^2*m-u 2^2*dot (back c u) (dir a b) by ring] at k
  unfold ortho
  rw [show dot ((3*c^2*m) • back c v) (dir a b) =
      3*u 2^2*w*dot (back c u) (dir a b) + 3*w*(c^2*m-u 2^2*dot (back c u) (dir a b)) by
      simp [w,dot];ring]
  exact dvd_add (dvd_mul_of_dvd_left t _) (dvd_mul_of_dvd_right k _)

theorem Aligned.tangent_lower (z : c ≠ 0) (h : m ≠ 0) (hq : 0 < q) (p : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (wide : Wide q a b D) (e : Aligned q c a b u)
    (s : (q:ℤ) ∣ cube u - m) (nv : v ≠ 0) (d : (q:ℤ) ∣ 3*polar v u) :
    D^2 ≤ 48*c^4*|m| * q * sz v := by
  obtain ⟨x,hx⟩ := least_exists hq a b
  have nz : (3*c^2*m) • back c v ≠ 0 :=
    smul_ne_zero (by exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ z)) h)
      (scale_nz z nv).2
  have b := hx.2.2 _ (e.from_tangent s d) nz
  rw [sc_sz,abs_mul,abs_of_nonneg (show 0 ≤ (3:ℤ)*c^2 by positivity)] at b
  have hsz := b.trans (mul_le_mul_of_nonneg_left (scale_sz z v).2 (by positivity))
  exact (smallest_lower hq hx p small wide).trans
    ((mul_le_mul_of_nonneg_left hsz (by positivity : (0:ℤ) ≤ 16*q)).trans (le_of_eq (by ring)))

#print axioms Aligned.tangent_lower

end Draw

end ThreeCubesResearch.QC
