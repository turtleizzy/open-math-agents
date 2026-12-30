import Mathlib

/-! Height and root multiplicity comparisons for a stable block of powers. -/
namespace ThreeCubesResearch.IX.Block

/-- In this comparison the common offset is 1/2 at either end.
The degree e+l in the height term is the left degree or the right
degree minus one. -/
theorem multiplicity {n a g i j : ℕ} {e l k w o y c c₀ d ξ H A u : ℝ}
    (he : k+g=e) (hg : u ≤ 2*k)
    (hw : 0 < w) (hy : 0 ≤ y) (hh : w+y ≤ H) (hk : 0 ≤ k)
    (hc : (o+i)*w ≤ c₀) (hd : d ≤ j*w)
    (hA : A = (e+l+1/2)*w-c-k*H)
    (hl : (l-o-3/2)*w+k*(H-w)-u*y < ξ)
    (hn : a*w+c₀-c+ξ-d-A < n*w) :
    a+i ≤ n+g+1+j := by
  have h1 := mul_le_mul_of_nonneg_left hh hk
  have h2 := mul_le_mul_of_nonneg_right hg hy
  have h3 := congrArg (fun t : ℝ => t*w) he
  by_contra! ht
  have h4 : (n:ℝ)+g+2+j ≤ a+i := by
    exact_mod_cast (show n+g+2+j ≤ a+i by omega)
  have h5 := mul_le_mul_of_nonneg_right h4 hw.le
  linarith

theorem transported {a b g i j I J n m D c d Z : ℝ}
    (hD : 0 ≤ D) (hZ : Z = c+d+(n+m-a-b)*D)
    (hn : a+i ≤ n+g+1+J) (hm : b+j ≤ m+g+1+I)
    (hc : 2*I*D ≤ c) (hd : 2*J*D ≤ d) :
    (i+j+I+J-2-2*g)*D ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_right hn hD
  have h2 := mul_le_mul_of_nonneg_right hm hD
  linarith

theorem budget {g e k w v H G L R C D A B Z x y p q : ℝ}
    (hA : A = (L-g+1/2)*w-C-k*(H-w))
    (hB : B = (R-g+1/2)*v-D-k*(G-v))
    (h1 : (L-3/2)*w+k*(H-w)-e*y < p)
    (h2 : (R-3/2)*v+k*(G-v)-e*x < q)
    (hp : p+q < A+B-Z)
    (he : 0 ≤ e) (hy : w+y ≤ H) (ht : v+x ≤ G) :
    C+D+(g-2)*(w+v)+(2*k-e)*(H+G-w-v)+Z < 0 := by
  have h := mul_le_mul_of_nonneg_left (show y+x ≤ H+G-w-v by linarith) he
  linarith

theorem sharper {g k w v H G L R C D A B Z p q : ℝ}
    (hA : A = (L-g+1/2)*w-C-k*(H-w))
    (hB : B = (R-g+1/2)*v-D-k*(G-v))
    (h1 : (L-1)*w ≤ p) (h2 : (R-1)*v ≤ q)
    (hp : p+q < A+B-Z) :
    C+D+k*(H+G-w-v)+Z < (3/2-g)*(w+v) := by linarith

#print axioms multiplicity
#print axioms transported
#print axioms budget
#print axioms sharper

end ThreeCubesResearch.IX.Block
