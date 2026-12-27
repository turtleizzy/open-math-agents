import Dec27TwoNormMap
import Dec26GUProduct
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! An integral test on the two projections of a rational coefficient array. -/

namespace ThreeCubesResearch.TwoNorm
open NormGrid ID.Twist SumOfThreeCubes

variable {n U B : ℤ} {d p q r w : ℚ} {W : Array3}

def den (n p q r w : ℚ) := n*r^2+(q+2*p)*w

/-- Homogeneous input coordinates. Two exact divisions suffice for integrality. -/
structure Integral (n : ℤ) (d p q r w : ℚ) (U B : ℤ) : Prop where
  hn : n ≠ 0
  hd : 1-d ≠ 0
  hp : p ≠ 0
  hw : w ≠ 0
  hD : den n p q r w ≠ 0
  hu : den n p q r w*U = 3*(1-d)*p^2
  hb : 3*p*den n p q r w*B = (q+2*p)^3-(n:ℚ)^2*r^3

theorem integral_equation (h : Integral n d p q r w U B)
    (he : equation n (1-d) (p/w) ((q+2*p)/w) (n*r/w) = 0) :
    ∃ A : ℤ, n = (A-B)^3+(U+B-A)^3+(A-U)^3 := by
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast h.hn
  have hw := h.hw
  have hp := h.hp
  have hD := h.hD
  let S := ((n:ℚ)*r*w+(q+2*p)^2)/den n p q r w
  have hs : den n p q r w*S = n*r*w+(q+2*p)^2 := mul_div_cancel₀ _ hD
  have hb : 3*p*B = (q+2*p)*S-n*r := by
    apply mul_left_cancel₀ hD
    have hB := h.hb
    unfold den at hs hB ⊢
    linear_combination hB-(q+2*p)*hs
  let D := ((n:ℚ)*r/w)^2+((q+2*p)/w)*n
  have hD' : D = n*den n p q r w/w^2 := by
    unfold D den
    field_simp
  have hD0 : D ≠ 0 := hD'.symm ▸ div_ne_zero (mul_ne_zero hn hD) (pow_ne_zero 2 hw)
  let l := (q+2*p)/w
  let t := ((n:ℚ)-l*(n*r/w))/D
  let a := (l*S+n*r/w-n*t)/(3*(1-d)*(p/w))
  have H : Mark n (1-d) (p/w) l (n*r/w) D S t U B a := by
    refine ⟨div_ne_zero hp hw,h.hd,hD0,rfl,?_,?_,?_,?_,?_⟩
    · rw [hD']
      unfold l
      field_simp
      linear_combination hs
    · unfold t
      exact mul_div_cancel₀ _ hD0
    · rw [hD']
      field_simp
      linear_combination h.hu
    · unfold l
      field_simp
      linear_combination hb
    · unfold a
      exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) h.hd)
        (div_ne_zero hp hw))
  have hA : (S:ℚ)-a=U+(B:ℚ)-S := by linarith only [H.sum he]
  have hh := (H.representation he).1
  rw [hA] at hh
  obtain ⟨A,hA⟩ := Dec26GU.rat_root (x:=S) (s:=6*U*B) (b:=n-3*U*B*(U+B))
    (by push_cast; linear_combination hh)
  rw [← hA] at hh
  exact ⟨A,by exact_mod_cast hh.symm⟩

theorem integral_norms (h : Integral n d p q r w U B) (hd : d ≠ 0)
    (he : N d (first d p q)=N (n*d) (second d p q r w)) :
    IsSumOfThreeCubes n :=
  by
    obtain ⟨A,hA⟩ := integral_equation h ((compare (by exact_mod_cast h.hn) hd h.hw).mp he)
    exact ⟨_,_,_,hA⟩

theorem integral_array {X Y : Row}
    (hx : X=collapse (n*d) d W)
    (hy : Y=collapse d (n*d) (transpose W)) (hp : p=index n d W)
    (h1 : X.s=X.t) (h2 : X.r-X.s=(1-d)*p) (hd : d ≠ 0)
    (h : Integral n d p (X.s+p) Y.t (-Y.s) U B) :
    IsSumOfThreeCubes n := by
  have he := from_array hx hy hp h1 h2 (by exact_mod_cast h.hn) hd h.hw
  obtain ⟨A,hA⟩ := integral_equation h he
  exact ⟨_,_,_,hA⟩

#print axioms integral_equation
#print axioms integral_norms
#print axioms integral_array

end ThreeCubesResearch.TwoNorm
