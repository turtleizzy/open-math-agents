import Dec27IDCoincidenceArea
import CubeDescentFamily

/-! Combine the adapted coordinates of a line and its cubic content.
The size constants encode the fixed plane equations and the angular region. -/
namespace ThreeCubesResearch.ID.Coincidence
open CubeDescentFamily

private theorem size_arithmetic {H T L C R J Z D f K : ℤ}
    (hh : 0 < H) (hc : 0 ≤ C) (hr : 0 ≤ R) (hd : 0 < D) (hl : 0 ≤ L)
    (ha : H ≤ C*T*L) (hb : T^3 ≤ R*H) (he : L^3 ≤ J*(D*f*K)) (hg : D ≤ Z*H) :
    D ≤ Z^2*C^3*R*J*f*K := by
  have step : H^3 ≤ C^3*(R*H)*(J*(D*f*K)) := by
    calc
      _ ≤ (C*T*L)^3 := pow_le_pow_left₀ hh.le ha _
      _ = C^3*T^3*L^3 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) he
        (by positivity) (by positivity)
  have h2 : H^2 ≤ C^3*R*J*D*f*K := by
    apply le_of_mul_le_mul_left _ hh
    calc
      _ = H^3 := by ring
      _ ≤ _ := step
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hd
  calc
    D*D ≤ (Z*H)^2 := by rw [sq]; exact mul_self_le_mul_self hd.le hg
    _ = Z^2*H^2 := by ring
    _ ≤ Z^2*(C^3*R*J*D*f*K) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

theorem content_bound {U V : Fin 4 → ℤ} {x y a b p q h k u v r s c d : ℤ}
    (hp : a*U 0+x*V 0=p ∧ a*U 1+x*V 1=0 ∧ a*U 2+x*V 2=h*u ∧ a*U 3+x*V 3=h*v)
    (hq : b*U 0+y*V 0=0 ∧ b*U 1+y*V 1=q ∧ b*U 2+y*V 2=k*r ∧ b*U 3+y*V 3=k*s)
    (hc : Scale c p h u v) (hd : Scale d q k r s) (hcd : c*d ≠ 0)
    (hne : u*s-v*r ≠ 0)
    {R J Z : ℤ} (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hT : (size u v*size r s)^3 ≤ R*(ht p h u v*ht q k r s))
    (hD : |a*b| ≤ Z*(ht p h u v*ht q k r s))
    {n : ℤ} {A B : Vector}
    (hL : lineSize U V ^ 3 ≤ J * |total B|)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : IsCoprime a x) (hy : IsCoprime b y)
    (hxy : a*y-x*b ≠ 0) (hB : total B ≠ 0)
    (hP : total (clearedLine A B x a)=n*a^3) (hQ : total (clearedLine A B y b)=n*b^3) :
    ∃ l f : ℤ, IsCoprime f l ∧ f ≠ 0 ∧ total (clearedLine A B l f)=n*f^3 ∧
      |a*b| ≤ Z^2 * |c*d| ^ 3*R*J* |f| * (linePolynomial n A B).content := by
  obtain ⟨l,f,hfl,hf,hr,he⟩ := secant n A B ha hb hx hy hxy hB hP hQ
  refine ⟨l,f,hfl,hf,hr,?_⟩
  have hxy' : a*y-b*x ≠ 0 := by rwa [mul_comm b x]
  have hline := line_bound hp hq hc hd hcd hxy' hne
  have hab := abs_pos.mpr (mul_ne_zero ha hb)
  have hh : 0 < ht p h u v*ht q k r s := by
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hZ h)) (lt_of_lt_of_le hab hD)
  rw [he,abs_mul (a*b) f] at hL
  exact size_arithmetic hh (abs_nonneg _) hR hab
    (by unfold lineSize; positivity) hline hT hL hD

#print axioms content_bound

end ThreeCubesResearch.ID.Coincidence
