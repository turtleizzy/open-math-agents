import Dec30LadderOverlap

/-! A linear identity at a squared modulus propagates to every marked pair at the lower modulus. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Switch Block

variable {B q p e : ℕ} {C r s L U V z w : ℤ} {A W Z : Vec} {d a : Sample}

def bare (d : Sample) (z : ℤ) : Sample := ⟨d.x,d.y,1,z⟩

theorem bare_tag (lat : Lattice A W B d.x d.y) (mk : Mark A W B d.x d.y z) :
    Tag A W B (bare d z) :=
  ⟨lat,z,mk,by simp [bare]⟩

theorem scalar_line (h : Along (B:ℤ) r s (scaled C (bare d z))) :
    (B:ℤ)∣C*(L*z-(U*d.x+V*d.y))-(L*s-U*C-V*r)*d.x := by
  obtain ⟨a,b⟩ := h.fst
  obtain ⟨u,v⟩ := h.snd
  refine ⟨L*u-V*a,?_⟩
  dsimp [bare,scaled] at b v
  linear_combination L*v-V*b

theorem propagate (ref : IsCoprime (B:ℤ) a.x) (big : Tag A W B (bare a w))
    (small : Tag A W B (bare d z)) (u : (B:ℤ)∣L*w-(U*a.x+V*a.y)) :
    (B:ℤ)∣|coeff A 0| *(L*z-(U*d.x+V*d.y)) := by
  obtain ⟨t,mk,_⟩ := big.lift
  obtain ⟨v,hv⟩ := reference ref mk
  let C := coeff A 0
  let R := L*(C*v*W 0^2)-U*C-V*(v*slope A W 2)
  have x : (B:ℤ)∣R := by
    apply ref.dvd_of_dvd_mul_right
    have e := scalar_line (L:=L) (U:=U) (V:=V) (all_along hv big)
    exact (dvd_sub_right (dvd_mul_of_dvd_right u C)).mp e
  have y := scalar_line (L:=L) (U:=U) (V:=V) (all_along hv small)
  have ll : (B:ℤ)∣C*(L*z-(U*d.x+V*d.y)) :=
    (dvd_sub_left (dvd_mul_of_dvd_left x d.x)).mp y
  rcases le_total 0 (coeff A 0) with a|a
  · rw [abs_of_nonneg a];exact ll
  · rw [abs_of_nonpos a,neg_mul];exact dvd_neg.mpr ll

theorem upper_line (hp : p.Prime) (eB : B=p^e) (eq : q=B*B)
    (h : Tag A Z q a) (l : ∀ i, (B:ℤ)∣W i-Z i) (n : 0< a.g) (bound : a.g≤ B)
    (law : L*a.k=a.g*(U*a.x+V*a.y)) :
    ∃ w : ℤ, Tag A W B (bare a w) ∧ (B:ℤ)∣L*w-(U*a.x+V*a.y) := by
  obtain ⟨w,mk,⟨b,f⟩⟩ := h.lift
  refine ⟨w,(bare_tag (d:=a) h.lat mk).lower (by rw [eq];exact dvd_mul_right _ _) l,
    halve hp eB n.ne' (by rw [abs_of_pos n];exact bound) ?_⟩
  rw [←eq]
  refine ⟨-L*b,?_⟩
  linear_combination law-L*f

#print axioms propagate
#print axioms upper_line

end ThreeCubesResearch.Ladder
